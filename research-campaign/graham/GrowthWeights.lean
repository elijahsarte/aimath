import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Distinct donors per test, two credits for a redirectable donor. -/
namespace Pebbling.GrowthWeights

theorem rigid (d q : ℕ) (bound : 2*q≤d+2)
    (terminal : d=0 → q=0) : q≤d := by omega

theorem flexible (d q dual : ℕ) (bound : 2*q≤d)
    (distinct : dual≤q) : q+dual≤d := by omega

theorem redirect (m R b J d q : ℕ)
    (account : 2*R+d+2*b=2*m+2+J)
    (failed : R+q+2*b≤m+2)
    (over : d<2*q) : b=0 ∧ R+q=m+2 := by omega

theorem routes (r loss points : ℕ) (enough : 4≤r+loss)
    (votes : min 2 r≤points) : 2≤points+loss := by omega

theorem total (E N H D Z S P C : ℕ)
    (slack : D+2*Z+2*S+2*H+4≤2*E) (matched : P≤Z)
    (count : 2*(E+N)≤2*P+2*H+S+C)
    (capacity : C≤D+2*N) : False := by omega

#print axioms rigid
#print axioms flexible
#print axioms redirect
#print axioms routes
#print axioms total
end Pebbling.GrowthWeights
