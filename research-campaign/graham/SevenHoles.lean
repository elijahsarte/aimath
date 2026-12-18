import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Seven holes, counting obstructed exit incidences. -/
namespace Pebbling.SevenHoles

theorem width (E H L : ℕ) (many : H+2≤E)
    (holes : 1+E+L+3≤7) : E=2 ∧ H=0 ∧ L≤1 ∨ E=3 ∧ H≤1 ∧ L=0 := by omega

theorem two (singles doubles : ℕ) (offers : singles+2*doubles=6)
    (holes : 1+2+singles+doubles+doubles≤7) : False := by omega

theorem three (D : ℕ) (charge : D+4≤2*3) (miss : 3≤D) : False := by omega

theorem two_offers (u : ℕ) (stock : 1≤u) (bound : u≤3) :
    (u=1 ∧ 1+3=4) ∨ (2≤u ∧ 1+2+3+3≤9) := by omega

#print axioms width
#print axioms two
#print axioms three
#print axioms two_offers
end Pebbling.SevenHoles
