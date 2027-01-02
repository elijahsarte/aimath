import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Absorbing terminal cuts with no incoming hypothesis. -/
namespace Pebbling.FiveSeparator

theorem alternatives (x t s : ℕ)
    (cost : x+t+3*s≤5)
    (direct : 2*(2-s)≤x)
    (third : s=0 → t=0 → 6≤x) :
    (x=4 ∧ t=1 ∧ s=0) ∨ (x=2 ∧ t=0 ∧ s=1) := by omega

theorem twoOutputs (spare separate losses : ℕ)
    (stock : spare≤1) (demand : 4≤spare+separate)
    (budget : separate+losses≤3) :
    spare=1 ∧ separate=3 ∧ losses=0 := by omega

#print axioms alternatives
#print axioms twoOutputs
end Pebbling.FiveSeparator
