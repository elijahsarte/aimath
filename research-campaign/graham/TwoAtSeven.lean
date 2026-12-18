import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Width and saturation at price nine. -/
namespace Pebbling.TwoAtSeven

theorem width (E H L : ℕ) (mass : H+2≤E) (holes : 1+E+L+2≤7) :
    (E=2 ∧ H=0 ∧ L≤2) ∨ (E=3 ∧ H≤1 ∧ L≤1) ∨ (E=4 ∧ L=0) := by omega

theorem sharing (single both vacant L : ℕ) (offers : single+2*both=4)
    (budget : single+both+vacant+L≤4) (need : both≤vacant) :
    L=0 ∧ both=vacant ∧ single+both+vacant=4 := by omega

theorem saturation (E d f J : ℕ) (width : E≤4)
    (charge : d+f+J+4≤2*E) (expensive : 2≤d ∧ 2≤f) :
    E=4 ∧ J=0 ∧ d=2 ∧ f=2 := by omega

#print axioms width
#print axioms sharing
#print axioms saturation
end Pebbling.TwoAtSeven
