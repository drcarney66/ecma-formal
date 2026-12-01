var o = { x: 1 };
function add(n) {
  if (n < 0) throw new RangeError("neg");
  return n + 10;
}
print("one");
o.x = 2;
var y = add(1);
print("two=" + y);
add(-1);
