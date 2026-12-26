class SmuggledClass (n : Nat) : Prop where
  upper : n ≤ n + 1

theorem forwarded (n : Nat) [SmuggledClass n] : n ≤ n + 1 :=
  SmuggledClass.upper

section
variable (n : Nat) [inst : SmuggledClass n]
theorem named : n ≤ n + 1 := by exact inst.upper
omit inst in
theorem omitted : n ≤ n + 1 := Nat.le_succ n
end
