import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Three disjoint alternative exits at eight vacancies. -/
namespace Pebbling.EightHoles

theorem impossible (E H Z S D C B : ℕ)
    (holes : E+H+Z+B+C≤7) (charge : D+2*C+2*Z+2*S+2*H+4≤2*E)
    (votes : 3*E≤2*H+S+3*Z+D+B+E*C) : False := by
  have : E≤7 := by omega
  have : E=0 ∨ E=1 ∨ E=2 ∨ E=3 ∨ E=4 ∨ E=5 ∨ E=6 ∨ E=7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> subst E <;> omega

theorem triple (E H : ℕ) (holes : E+H+3≤7)
    (vacancy : 1≤H) (many : 3≤E) : E=3 ∧ H=1 := by omega

theorem capacity (m R d b J q : ℕ)
    (account : 2*R+d+2*b=2*m+2+J)
    (failed : R+q+2*b≤m+2) :
    q≤d ∨ (d=0 ∧ q=1 ∧ R=m+1 ∧ b=0) := by omega

#print axioms impossible
#print axioms triple
#print axioms capacity
end Pebbling.EightHoles
