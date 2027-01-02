import Mathlib.Tactic.Linarith

namespace Pebbling.Spider

/-- Increasing the arm scale from a to 2a, with y new column outputs. -/
theorem column_step (a p s x y z : ℕ) (pos : 1 ≤ a)
    (prev : s + p ≤ a*(x+p)) (next : x+z+p ≤ 2*(y+p)) :
    s+z+p ≤ 2*a*(y+p) := by
  nlinarith [Nat.mul_le_mul_left a next,Nat.mul_le_mul_right z pos]

theorem compression (M p L U Q Y : ℕ)
    (large : p*(L*M+U) ≤ Q + M*Y + p*(U+(M-1)))
    (many : p ≤ Q) (pos : 1 ≤ M) :
    p*L ≤ Q+Y := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have h := Nat.mul_le_mul_left (M-1) many
  have eq (n : ℕ) : (M-1)*n+n = M*n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  nlinarith only [large,h,eq p,eq Q]

theorem credit (M a p Q : ℕ) (ha : 2*a ≤ M) (hp : 0 < a) (small : Q < p) :
    2*a*p+Q ≤ (M+a)*p := by
  nlinarith [Nat.mul_le_mul_right p ha, Nat.mul_le_mul_left p hp]

theorem joint (M a b p Q : ℕ) (ha : 2*a ≤ M) (hb : 2*b ≤ M)
    (pos : 0 < b) (order : 8 ≤ p) (small : Q < p) :
    2*a*p + 8*b + Q ≤ (M+a+b)*p := by
  nlinarith [Nat.mul_le_mul_right p ha, Nat.mul_le_mul_right p hb,
    Nat.mul_le_mul_right b order, Nat.mul_le_mul_left p pos]

end Pebbling.Spider
#print axioms Pebbling.Spider.compression
#print axioms Pebbling.Spider.credit
#print axioms Pebbling.Spider.joint
