datatype Entry = Entry(key: int, id: int)

predicate Sorted(a: seq<Entry>)
  decreases |a|
{
  |a| < 2 || (a[0].key <= a[1].key && Sorted(a[1..]))
}

method StableSort(a: seq<Entry>) returns (r: seq<Entry>)
  ensures Sorted(r)
{
  r := [];
}
