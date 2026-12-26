datatype State = State(left: nat, right: nat)

predicate Safe(s: State)
{
  s.left == 0 || s.right == 0 || s.left == s.right
}

lemma Initial()
  ensures Safe(State(0, 0))
{}

method {:axiom} Step(s: State, v: nat) returns (r: State)
  requires Safe(s)
  ensures Safe(r)
  ensures s.left != 0 ==> r.left == s.left
  ensures s.right != 0 ==> r.right == s.right
