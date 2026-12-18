import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Price and congestion alternatives for one overcharged exit. -/
namespace Pebbling.WeightedExits

theorem force (L H d q : ℕ) (hit : H+2+d < L)
    (pool : L ≤ 2*q+H) : d+2 < 2*q ∧ 2 ≤ q := by omega

theorem budget (E H h a d s : ℕ) (excess : 2*H+4+d ≤ 2*E)
    (fold : 5+E+a ≤ h) (save : H=0 → s=1) :
    (a=0 ∧ 10 ≤ h+2+s) ∨
    (d≤1 ∧ 10 ≤ h+2+s) ∨
    (d≤3 ∧ 12 ≤ h+2+s) ∨
    (a=1 ∧ 13 ≤ h+2+s) ∨
    (d≤5 ∧ 14 ≤ h+2+s) ∨ 16 ≤ h+2+s ∨
    (a=2 ∧ d=6 ∧ H≤1 ∧ 12≤h) := by
  by_cases z : H=0
  · have := save z
    omega
  omega

theorem two_relays (H L busy : ℕ) (small : H≤1)
    (hit : H+8<L) (capacity : L ≤ 2*busy+4*H) :
    2 ≤ busy := by omega

#print axioms force
#print axioms budget
#print axioms two_relays
end Pebbling.WeightedExits
