import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Count the first eight offers and failures on the new row. -/
namespace Pebbling.ThirteenExits

theorem donor (n E H D Z S : ℕ) (width : 8+E≤n) (small : n≤13)
    (slack : D+2*Z+2*S+2*H+4≤2*E) : D+Z+S<8 := by omega

theorem second (n E H D Z S K : ℕ) (small : n≤13)
    (slack : D+2*Z+2*S+2*H+4≤2*E)
    (bad : 2*K≤D) (width : 8+E≤n) :
    H+Z+S+K+(n-(8+E))<4 := by omega

theorem tight (m R b J d : ℕ) (account : 2*R+d+2*b=2*m+2+J)
    (low : d≤1) (failed : R+1+2*b≤m+2) :
    b=0 ∧ R=m+1 ∧ J=d := by omega

#print axioms donor
#print axioms second
#print axioms tight
end Pebbling.ThirteenExits
