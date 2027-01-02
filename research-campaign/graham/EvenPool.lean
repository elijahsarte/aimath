import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Half of an even pool. T denotes excess doubled charge. -/
namespace Pebbling.EvenPool

theorem top (H T L q : ℕ) (positive : 0 < T)
    (votes : H+2+2*T ≤ L) (pool : L ≤ 2*q+H) :
    T+2 < 2*q := by omega

theorem sparse (H T E a h s : ℕ)
    (capacity : T ≤ H+2) (source : 2*H+4+T ≤ 2*E)
    (fold : 5+E+a ≤ h) (save : H=0 → s=1) :
    (a=0 ∧ 10 ≤ h+2+s) ∨ (T≤1 ∧ a=1 ∧ 10 ≤ h+2) ∨
    (T≤3 ∧ 12 ≤ h+2+s) ∨ (T=4 ∧ 14 ≤ h+2) ∨ 16 ≤ h+2 := by
  by_cases z : H=0
  · have := save z
    omega
  omega

theorem ties (T d e f : ℕ) (budget : d+e+f ≤ T)
    (miss : T ≤ 2*d) (miss' : T ≤ 2*e) : f=0 := by omega

#print axioms top
#print axioms sparse
#print axioms ties
end Pebbling.EvenPool
