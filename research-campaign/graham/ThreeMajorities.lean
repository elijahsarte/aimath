import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Prices for the cheapest forced branch among three. -/
namespace Pebbling.ThreeMajorities

theorem price (h E H a b c : ℕ)
    (many : H+2 ≤ E) (sorted : a ≤ b ∧ b ≤ c)
    (folded : 5+E+a+b+c ≤ h)
    (saving : ℕ) (cheap : H=0 → saving=1) :
    (a=0 ∧ 10 ≤ h+2+saving) ∨
    (a=1 ∧ (b=1 ∨ E=H+2) ∧ 13 ≤ h+2+saving) ∨
    16 ≤ h+2+saving := by
  by_cases h0 : H = 0
  · have := cheap h0
    omega
  omega

theorem tight (H E W d q : ℕ) (eq : E = H+2) (upper : W ≤ 2*E)
    (budget : d+2*H+4 ≤ W) (enough : 2 ≤ q) : d+2 < 2*q := by omega

theorem folding (h E A U : ℕ) (split : h = E+A+U)
    (packing : 5 ≤ U) : 5+E+A ≤ h := by omega

#print axioms price
#print axioms tight
#print axioms folding
end Pebbling.ThreeMajorities
