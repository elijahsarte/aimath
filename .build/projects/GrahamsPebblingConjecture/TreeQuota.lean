import Mathlib.Tactic.Linarith

namespace Pebbling.TreeQuota

/-- Pairing exceptional branches loses at most one delivery per pair. -/
theorem many (A t k Q : ℕ) (scale : 8 ≤ A) (two : 2 ≤ t)
    (budget : k*A+t*(A-1) < Q*A) :
    k+1+(t+1)/2 ≤ Q := by
  by_contra! bad
  have g : ((t+1)/2)*A ≤ t*(A-1) := by
    have e : 3*((t+1)/2) ≤ 2*t := by omega
    have g : 2*A ≤ 3*(A-1) := by omega
    nlinarith [Nat.mul_le_mul_right A e,Nat.mul_le_mul_left t g]
  have le' : Q ≤ k+(t+1)/2 := by omega
  nlinarith [Nat.mul_le_mul_right A le']

theorem unique (A k Q z : ℕ) (scale : 8 ≤ A)
    (budget : k*A+(A-1)+z < Q*A) (tight : Q ≤ k+1) :
    z = 0 ∧ Q = k+1 := by
  have e : k < Q := by
    by_contra! le
    have := Nat.mul_le_mul_right A le
    omega
  have eq : Q = k+1 := by omega
  rw [eq,Nat.succ_mul] at budget
  omega

theorem spare (q p B : ℕ) (pos : 1 ≤ q) (order : 8 ≤ p)
    (supply : (2*q+1)*p ≤ B) : 2*q*p+8 ≤ B ∧ 8+p ≤ B := by
  constructor <;> nlinarith [Nat.mul_le_mul_right p pos]

end Pebbling.TreeQuota
#print axioms Pebbling.TreeQuota.many
#print axioms Pebbling.TreeQuota.unique
#print axioms Pebbling.TreeQuota.spare
