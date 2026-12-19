import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Vacant gateway with an occupied exit. -/
namespace Pebbling.FiveSpare

theorem slots (isolated singles multiple missing : ℕ)
    (one : missing≤1) (tokens : isolated+singles+multiple+missing=6)
    (available : isolated≤3)
    (capacity : singles+2*multiple≤2*(3-isolated)) :
    (isolated=0 ∧ ((missing=0 ∧ multiple=0 ∧ singles=6) ∨
      (missing=1 ∧ ((multiple=0 ∧ singles=5) ∨
      (multiple=1 ∧ singles=4))))) ∨
    (isolated=1 ∧ singles=4 ∧ multiple=0 ∧ missing=1) := by omega

theorem sparePrices : 2+2+1≤7 ∧ 2+3+1≤7 ∧ 3+4≤7 := by decide

#print axioms slots
#print axioms sparePrices
end Pebbling.FiveSpare
