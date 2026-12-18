import Mathlib.Data.Nat.Basic

/- OpenAI Codex. At six holes every exceptional emitter starts occupied. -/
namespace Pebbling.SixHoles

theorem width (E H L : ℕ) (many : H+2≤E)
    (without : 1+E+3≤6) (withVacancy : 0<L → 1+E+1+3≤6) :
    E=2 ∧ H=0 ∧ L=0 := by omega

theorem only_emitter (s t : ℕ) (odd : s=1 ∨ s=3)
    (emit : 2≤s+t) (stock : s+t≤3)
    (failure : s+t=3 → 8<s+2*t+3) :
    s=1 ∧ t=1 := by omega

theorem alternative (outside own : ℕ)
    (three : 3≤outside) (one : 1≤own) (bound : outside+own≤3) :
    False := by omega

#print axioms width
#print axioms only_emitter
#print axioms alternative
end Pebbling.SixHoles
