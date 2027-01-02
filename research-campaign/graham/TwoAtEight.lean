import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Isolate the two possible costly branch counts. -/
namespace Pebbling.TwoAtEight

theorem reduce (E H Z S D C B : ℕ)
    (holes : E+H+Z+B+C≤7) (charge : D+2*C+2*Z+2*S+2*H+4≤2*E)
    (votes : 2*E≤2*H+S+2*Z+D+B+E*C)
    (vacant : 0<C → E+H+B+C+1≤7) :
    H=0 ∧ Z=0 ∧ S=0 ∧
    ((C=0 ∧ E+B≥6 ∧ B≥4) ∨ (C=2 ∧ E=4 ∧ B=0 ∧ D=0)) := by
  have : E=2 ∨ E=3 ∨ E=4 ∨ E=5 ∨ E=6 ∨ E=7 := by omega
  rcases this with h|h|h|h|h|h <;> subst E <;> omega

#print axioms reduce
end Pebbling.TwoAtEight
