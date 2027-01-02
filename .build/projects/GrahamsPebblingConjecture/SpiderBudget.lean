import Mathlib.Tactic.Linarith

namespace Pebbling.Spider

/-- Charge two tips for one central delivery and shorten both arms. -/
theorem two_tips (p a b M d R : ℕ) (ha : 2*a ≤ M) (hb : 2*b ≤ M) :
    2*a*p + 2*b*p + p*(R+d*M) ≤ p*(R+a+b+(d+1)*M) := by
  have h : a+b ≤ M := by omega
  nlinarith [Nat.mul_le_mul_left p h]

/-- Pay for the target-side segment and discard all handle layers. -/
theorem interior (L M N : ℕ) (hl : 2 ≤ L) (hm : 2 ≤ M) (hn : 2 ≤ N) :
    L*M + N + (L-1) ≤ L*N*M := by
  have e : 2*L ≤ L*M := by nlinarith
  have f : 4 ≤ L*M := by omega
  have h : 2*(N-2) ≤ L*M*(N-2) := Nat.mul_le_mul_right _ (by omega)
  have eq : L*M*(N-2) + L*M*2 = L*N*M := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hn]; rw [Nat.mul_right_comm]
  omega

theorem short_leaf (L M B : ℕ) (hl : 2 ≤ L) (hb : 2*L ≤ B) (hm : B ≤ M) :
    L*M + (B-1) + (L-1) ≤ M*B + (L-1) := by
  have e : 2*B ≤ M*L := by nlinarith
  have g : 2*(M*L) ≤ M*B := by nlinarith [Nat.mul_le_mul_left M hb]
  rw [Nat.mul_comm L M]
  omega

end Pebbling.Spider
#print axioms Pebbling.Spider.two_tips
#print axioms Pebbling.Spider.interior
#print axioms Pebbling.Spider.short_leaf
