method CheckKey(presented: int, expected: int) returns (ok: bool)
  ensures ok <==> presented == expected
{
  ok := presented == expected;
}
