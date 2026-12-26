import Std

abbrev Entry := Nat × Nat

def byKey (a b : Entry) : Bool := decide (a.1 ≤ b.1)

def stableSort (xs : List Entry) : List Entry := xs.mergeSort byKey

-- Every sorted subsequence survives, in particular each run of equal keys.
def Stable (xs ys : List Entry) : Prop :=
  ∀ zs : List Entry, zs.Pairwise byKey → zs.Sublist xs → zs.Sublist ys

theorem stableSort_spec (xs : List Entry) :
    (stableSort xs).Pairwise byKey ∧
    (stableSort xs).Perm xs ∧
    Stable xs (stableSort xs) := by
  have trans : ∀ a b c, byKey a b → byKey b c → byKey a c := by
    simp only [byKey, decide_eq_true_eq]
    exact fun _ _ _ hab hbc => Nat.le_trans hab hbc
  have total : ∀ a b, (byKey a b || byKey b a) = true := by
    intro a b
    simpa [byKey] using Nat.le_total a.1 b.1
  exact ⟨List.pairwise_mergeSort trans total xs, List.mergeSort_perm xs byKey,
         fun _ hsub hin => List.sublist_mergeSort trans total hsub hin⟩
