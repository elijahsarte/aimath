import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Deficit cost of a branch with no available emission. -/
namespace Pebbling.TwoMajorities

theorem unused (d m R z J : ℕ) (empty : R+z=m)
    (account : 2*R+d=2*m+2+J) : 2+2*z ≤ d := by omega

theorem price (h H E W a b d e s : ℕ)
    (count : H+2 ≤ E) (weight : W ≤ 2*E)
    (budget : d+e+2*H+4 ≤ W) (fold : 5+E+a+b ≤ h)
    (discount : H=0 → s=1) :
    (a=0 ∧ 10 ≤ h+2+s) ∨ (b=0 ∧ 10 ≤ h+2+s) ∨
    (12 ≤ h+2+s ∧
      (d < 4 ∨ e < 2 ∨ (a=1 ∧ 13 ≤ h+2+s) ∨ 16 ≤ h+2+s)) := by
  by_cases z : H=0
  · have := discount z
    omega
  omega

theorem receipts (t u s : ℕ) (used : t+u=4) (direct : 2 ≤ t)
    (discount : s ≤ 1) :
    2*t+4*u ≤ 12 ∧ (u=0 → 2*t+4*u+s ≤ 12) := by omega

#print axioms unused
#print axioms price
#print axioms receipts
end Pebbling.TwoMajorities
