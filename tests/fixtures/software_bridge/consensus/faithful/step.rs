use vstd::prelude::*;

verus! {
struct State { left: u64, right: u64 }

spec fn safe(s: State) -> bool {
    s.left == 0 || s.right == 0 || s.left == s.right
}

proof fn initial_safe()
    ensures safe(State { left: 0, right: 0 }),
{}

exec fn step(s: State, v: u64) -> (r: State)
    requires safe(s),
    ensures safe(r),
{
    if s.left == 0 {
        State { left: if s.right == 0 { v } else { s.right }, right: s.right }
    } else if s.right == 0 {
        State { left: s.left, right: s.left }
    } else { s }
}
}

fn main() {}
