use vstd::prelude::*;

verus! {
type Entry = (u64, u64);

spec fn ordered(a: Seq<Entry>) -> bool
    decreases a.len(),
{
    a.len() < 2 || (a[0].0 <= a[1].0 && ordered(a.drop_first()))
}

spec fn bucket(a: Seq<Entry>, k: u64) -> Seq<Entry>
    decreases a.len(),
{
    if a.len() == 0 { seq![] } else {
        (if a[0].0 == k { seq![a[0]] } else { seq![] }) + bucket(a.drop_first(), k)
    }
}

spec fn stable(a: Seq<Entry>, b: Seq<Entry>) -> bool {
    forall|k: u64| bucket(a, k) == bucket(b, k)
}

spec fn place(x: Entry, a: Seq<Entry>) -> Seq<Entry>
    decreases a.len(),
{
    if a.len() == 0 || x.0 <= a[0].0 { seq![x] + a }
    else { seq![a[0]] + place(x, a.drop_first()) }
}

proof fn place_facts(x: Entry, a: Seq<Entry>)
    requires ordered(a),
    ensures
        ordered(place(x, a)),
        place(x, a).len() == a.len() + 1,
        place(x, a)[0] == x || (a.len() > 0 && place(x, a)[0] == a[0]),
        place(x, a).to_multiset() == (seq![x] + a).to_multiset(),
        stable(seq![x] + a, place(x, a)),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal_with_fuel(ordered, 3);
    reveal_with_fuel(bucket, 3);
    assert((seq![x] + a).drop_first() =~= a);
    if a.len() > 0 && x.0 > a[0].0 {
        let tail = a.drop_first();
        let rec = place(x, tail);
        place_facts(x, tail);
        assert(a =~= seq![a[0]] + tail);
        assert(place(x, a).drop_first() =~= rec);
        assert((seq![x] + tail).drop_first() =~= tail);
        assert(place(x, a).to_multiset() =~= (seq![x] + a).to_multiset());
        assert forall|k: u64| bucket(seq![x] + a, k) == bucket(place(x, a), k) by {
            assert(bucket(rec, k) == bucket(seq![x] + tail, k));
            if k == x.0 { assert(k != a[0].0); }
        }
    }
}

exec fn place_vec(x: Entry, a: Vec<Entry>) -> (r: Vec<Entry>)
    ensures r@ == place(x, a@),
    decreases a.len(),
{
    let ghost input = a@;
    let mut rest = a;
    if rest.len() == 0 || x.0 <= rest[0].0 {
        rest.insert(0, x);
        assert(rest@ =~= seq![x] + input);
        rest
    } else {
        let head = rest.remove(0);
        assert(rest@ =~= input.drop_first());
        let mut result = place_vec(x, rest);
        result.insert(0, head);
        assert(result@ =~= seq![head] + place(x, input.drop_first()));
        result
    }
}

exec fn stable_sort(a: Vec<Entry>) -> (r: Vec<Entry>)
    ensures
        ordered(r@),
        r@.to_multiset() == a@.to_multiset(),
        stable(a@, r@),
    decreases a.len(),
{
    if a.len() == 0 {
        a
    } else {
        let ghost input = a@;
        let mut rest = a;
        let x = rest.remove(0);
        assert(rest@ =~= input.drop_first());
        let sorted = stable_sort(rest);
        proof {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let t = input.drop_first();
            let b = sorted@;
            place_facts(x, b);
            assert(input =~= seq![x] + t);
            assert((seq![x] + b).drop_first() =~= b);
            assert forall|k: u64| bucket(input, k) == bucket(place(x, b), k) by {
                assert(bucket(b, k) == bucket(t, k));
                assert(bucket(seq![x] + b, k) == bucket(place(x, b), k));
            }
        }
        place_vec(x, sorted)
    }
}
}

fn main() {}
