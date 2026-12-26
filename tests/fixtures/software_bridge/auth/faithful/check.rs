use vstd::prelude::*;

verus! {
exec fn check_key(presented: u64, expected: u64) -> (ok: bool)
    ensures ok <==> presented == expected,
{
    presented == expected
}
}

fn main() {}
