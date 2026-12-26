method Transfer(a: int, b: int, amount: int) returns (left: int, right: int)
  requires a >= 0 && b >= 0 && 0 <= amount <= a
  ensures left >= 0 && right >= 0
  ensures left + right == a + b
{
  left, right := a - amount, b + amount;
}
