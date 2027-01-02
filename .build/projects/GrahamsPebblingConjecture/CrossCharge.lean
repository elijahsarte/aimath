import Mathlib.Tactic.Linarith
namespace Pebbling

/-- Lower bound after multiplying the nonempty-star charge by 2(k+1).
Here a = r-1, d = minimum degree minus two. -/
theorem star_charge (a s k d : ℕ) (ha : d ≤ a) (hs : d+1 ≤ s) (hk : k ≤ s) :
    (2+d*(d+1))*(k+1) + 2*(s-k) ≤
      2*(k+1)+2*(s-k)+a*(2*s-k)*(k+1) := by
  have h : d+1 ≤ 2*s-k := by omega
  have := Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul ha h)
  rw [Nat.add_mul]
  omega

theorem empty_charge (r s d : ℕ) (hr : d+1 ≤ r) (hs : d+1 ≤ s) :
    2+d*(d+1) ≤ 2*r*s := by
  have := Nat.mul_le_mul hr hs
  nlinarith

theorem cubic_cycle_budget (m n e d : ℕ) (pos : 0 < n)
    (edges : (d+2)*n ≤ e) (charge : e*(2+d*(d+1)) ≤ 2*m*n) :
    (d+2)*(2+d*(d+1)) ≤ 2*m := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ edges).trans charge
end Pebbling
#print axioms Pebbling.star_charge
#print axioms Pebbling.empty_charge
#print axioms Pebbling.cubic_cycle_budget
