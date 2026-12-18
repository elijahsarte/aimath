import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Global deficit and price bounds for partial exit coverage. -/
namespace Pebbling.MajorityOffers

theorem majority (W H L q : ℕ) (weight : 2*H+4 ≤ W) (hit : W < 2*L)
    (pool : L ≤ 2*q+H) : H+3 ≤ L ∧ 2 ≤ q := by omega

theorem simultaneous (W H L M q t d e : ℕ)
    (budget : d+e+2*H+4 ≤ W)
    (left : L ≤ 2*q+H) (right : M ≤ 2*t+H)
    (cover : W < L+M) : d+2 < 2*q ∨ e+2 < 2*t := by omega

theorem defeat (m R b j d q : ℕ)
    (deficit : 2*R+d+2*b=2*m+2+j)
    (excess : d+2 < 2*q) : m+3 ≤ R+q+b := by omega

theorem cheap_pair (h a b c d : ℕ) (ordered : 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (holes : 7+a+b+c+d ≤ h) : 16 ≤ h+2 ∨ (b=1 ∧ 13 ≤ h+2) := by omega

#print axioms majority
#print axioms simultaneous
#print axioms defeat
#print axioms cheap_pair
end Pebbling.MajorityOffers
