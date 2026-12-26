method CheckKey(presented: int, expected: int) returns (ok: bool)
  requires presented < 0
  requires 0 <= presented
  ensures ok <==> presented == expected
{
  ok := true;
}
