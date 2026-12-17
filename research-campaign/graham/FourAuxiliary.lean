import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Cost of an augmented solution through one fixed gateway. -/
namespace Pebbling.FourAuxiliary

theorem reserve (E q h s t u : ℕ)
    (many : 2 ≤ E) (supply : q ≤ E) (holes : 5+E ≤ h)
    (units : s+t+u=4) (used : u ≤ q)
    (priority : 0 < u → 0 < s) :
    s+2*t+3*u ≤ h+2 := by omega

theorem empty (E h s t u : ℕ) (many : 2 ≤ E) (holes : 9+E ≤ h)
    (units : s+t+u=4) : s+2*t+3*u ≤ h+2 := by omega

#print axioms reserve
#print axioms empty
end Pebbling.FourAuxiliary
