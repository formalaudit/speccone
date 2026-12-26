import Lean

/-!
Environment-side companion to speccone. Target Lean 4.35.
Import this module and the project in a fresh driver, then call
  run_meta SpecConeMeta.audit (Name.mkSimple "exampleTheorem")
Use a fully qualified quoted name for a namespaced declaration.
-/
namespace SpecConeMeta
open Lean Meta

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]?.getD env.header.mainModule
  | none => env.header.mainModule

private def canonical (env : Environment) (n : Name) : Bool :=
  let m := origin env n
  ["Init", "Std", "Mathlib"].any fun s => (Name.mkSimple s).isPrefixOf m

private def logical (n : Name) : Bool :=
  ["Eq", "And", "Or", "Iff", "Not", "Exists", "True", "False", "Nonempty"].any
    fun s => n == Name.mkSimple s

/-- Inspect binders after reducing aliases. Traverse conjunctions independently. -/
private def records (env : Environment) (ty : Expr) : Nat → MetaM (Array Name)
  | 0 => do
    logWarning "Stopped at conjunction depth limit"
    return #[]
  | fuel + 1 => forallTelescopeReducing ty fun xs body => do
    let mut found := #[]
    for x in xs do
      let t ← whnf (← inferType x)
      if let some n := t.getAppFn.constName? then
        if (getStructureInfo? env n).isSome && !canonical env n && !logical n then
          found := found.push n
    let b ← whnf body
    if b.isAppOfArity (Name.mkSimple "And") 2 then
      for child in b.getAppArgs do
        found := found ++ (← records env child fuel)
    return found

private def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ b => stripForalls b
  | e => e

/-- Candidate outputs only. Parameters may still impose conditions. -/
private def produces (ty : Expr) (r : Name) : Bool :=
  let t := stripForalls ty
  if t.isAppOf r then true
  else if t.isAppOf (Name.mkSimple "Nonempty") || t.isAppOf (Name.mkSimple "Inhabited") then
    t.getAppArgs.any fun arg => arg.isAppOf r
  else false

private def consumes (r : Name) : Expr → Bool
  | .forallE _ a b _ => a.isAppOf r || consumes r b
  | .mdata _ b => consumes r b
  | _ => false

private def producers (env : Environment) (r : Name) : Array Name := Id.run do
  let mut result := #[]
  for (n, ci) in env.constants do
    match ci with
    | .defnInfo _ | .opaqueInfo _ | .thmInfo _ =>
      if produces ci.type r && !consumes r ci.type then
        result := result.push n
    | _ => pure ()
  return result

/-- Only report raw projection nodes on relevant record types. Field indices are zero based. -/
private def rawProjections (rs : Array Name) : Expr → Array (Name × Nat)
  | .proj s i x =>
    let nested := rawProjections rs x
    if rs.contains s then nested.push (s, i) else nested
  | .app f a => rawProjections rs f ++ rawProjections rs a
  | .lam _ t b _ | .forallE _ t b _ => rawProjections rs t ++ rawProjections rs b
  | .letE _ t v b _ => rawProjections rs t ++ rawProjections rs v ++ rawProjections rs b
  | .mdata _ b => rawProjections rs b
  | _ => #[]

/-- Emit kernel facts and local review candidates without adding declarations. -/
def audit (target : Name) : MetaM Unit := do
  let env ← getEnv
  let ci ← getConstInfo target
  let axs ← collectAxioms target
  logInfo m!"{target} transitive axioms {axs.toList}"
  let names := ci.type.getUsedConstants.filter fun n => !logical n
  let grounded := names.filter (canonical env)
  logInfo m!"Direct nonlogical type constants from Init/Std/Mathlib: {grounded.size}/{names.size}"
  let mut rs : Array Name := #[]
  for r in (← records env ci.type 64) do
    if !rs.contains r then
      rs := rs.push r
      let candidates := producers env r
      if candidates.isEmpty then
        logWarning m!"S1 {r}: no declaration returning this record, Nonempty or Inhabited found"
      else
        logInfo m!"{r} candidate producers {candidates.toList}"
  let some proof := ci.value? true | do
    logWarning m!"{target}: proof body unavailable in this environment"
    return
  for (s, i) in rawProjections rs proof do
    let field := (getStructureFields env s)[i]?.getD Name.anonymous
    logInfo m!"S2 Expr.proj {s} index {i} field {field}"
  for n in proof.getUsedConstants do
    if let some s := env.getProjectionStructureName? n then
      if rs.contains s then
        logInfo m!"S2 named projection {n} of {s}"

end SpecConeMeta
