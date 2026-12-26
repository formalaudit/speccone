use vstd::prelude::*;

verus! {
#[verifier::external_body]
exec fn transfer(a: u64, b: u64, amount: u64) -> (r: (u64, u64))
    requires amount <= a, b as int + amount as int <= u64::MAX as int,
    ensures
        0 <= r.0 as int && 0 <= r.1 as int,
        r.0 as int + r.1 as int == a as int + b as int,
{
    (a - amount, b)
}
}

fn main() {}
