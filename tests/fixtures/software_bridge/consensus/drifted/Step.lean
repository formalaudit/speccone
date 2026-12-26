import Std

structure State where
  left : Nat
  right : Nat

def Safe (s : State) : Prop :=
  s.left = 0 ∨ s.right = 0 ∨ s.left = s.right

def step (s : State) (v : Nat) : State := ⟨v, s.right⟩

theorem initial_safe : Safe ⟨0, 0⟩ := by simp [Safe]

structure Transition where
  before : State
  vote : Nat
  initial : Safe before
  preserved : Safe (step before vote)

theorem step_safe (t : Transition) :
    Safe (step t.before t.vote) := t.preserved
