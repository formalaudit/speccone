datatype Entry = Entry(key: int, id: int)

predicate Sorted(a: seq<Entry>)
  decreases |a|
{
  |a| < 2 || (a[0].key <= a[1].key && Sorted(a[1..]))
}

function Bucket(a: seq<Entry>, k: int): seq<Entry>
  decreases |a|
{
  if |a| == 0 then []
  else (if a[0].key == k then [a[0]] else []) + Bucket(a[1..], k)
}

ghost predicate Stable(a: seq<Entry>, r: seq<Entry>)
{
  forall k: int :: Bucket(r, k) == Bucket(a, k)
}

function Place(x: Entry, a: seq<Entry>): (r: seq<Entry>)
  requires Sorted(a)
  ensures Sorted(r)
  ensures multiset(r) == multiset([x] + a)
  ensures Stable([x] + a, r)
  ensures |r| == |a| + 1
  ensures r[0] == x || (|a| > 0 && r[0] == a[0])
  decreases |a|
{
  if |a| == 0 || x.key <= a[0].key then [x] + a
  else
    assert a == [a[0]] + a[1..];
    assert x.key != a[0].key;
    [a[0]] + Place(x, a[1..])
}

method StableSort(a: seq<Entry>) returns (r: seq<Entry>)
  ensures Sorted(r)
  ensures multiset(r) == multiset(a)
  ensures Stable(a, r)
  decreases |a|
{
  if |a| == 0 {
    r := [];
  } else {
    var tail := StableSort(a[1..]);
    r := Place(a[0], tail);
    assert a == [a[0]] + a[1..];
    forall k: int
      ensures Bucket(r, k) == Bucket(a, k)
    {
      assert Bucket(tail, k) == Bucket(a[1..], k);
      assert Bucket(r, k) == Bucket([a[0]] + tail, k);
    }
  }
}
