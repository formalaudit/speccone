import Std

structure State where
  left : Nat
  right : Nat

def Safe (s : State) : Prop :=
  s.left = 0 ∨ s.right = 0 ∨ s.left = s.right

def step (s : State) (v : Nat) : State :=
  if s.left = 0 then ⟨if s.right = 0 then v else s.right, s.right⟩
  else if s.right = 0 then ⟨s.left, s.left⟩ else s

theorem initial_safe : Safe ⟨0, 0⟩ := by simp [Safe]

theorem step_safe (s : State) (v : Nat) (h : Safe s) :
    Safe (step s v) := by
  by_cases l : s.left = 0 <;> by_cases r : s.right = 0 <;>
    simp [step, l, r, Safe] at h ⊢ <;> assumption
