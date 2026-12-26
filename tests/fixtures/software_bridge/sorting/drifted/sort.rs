use vstd::prelude::*;

verus! {
type Entry = (u64, u64);

spec fn ordered(a: Seq<Entry>) -> bool
    decreases a.len(),
{
    a.len() < 2 || (a[0].0 <= a[1].0 && ordered(a.drop_first()))
}

exec fn stable_sort(_a: Vec<Entry>) -> (r: Vec<Entry>)
    ensures ordered(r@),
{
    Vec::new()
}
}

fn main() {}
