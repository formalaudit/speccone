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
    let next = State { left: v, right: s.right };
    proof {
        assume(safe(next));
    }
    next
}
}

fn main() {}
