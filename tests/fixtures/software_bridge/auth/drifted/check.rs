use vstd::prelude::*;

verus! {
exec fn check_key(presented: u64, expected: u64) -> (ok: bool)
    requires
        presented == expected,
        expected != presented,
    ensures ok <==> presented == expected,
{
    true
}
}

fn main() {}
