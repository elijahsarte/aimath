import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Routing after a one-hole bypass. -/
namespace Pebbling.SixBypass

theorem distinct {α : Type} (a b c d f : α)
    (h : a ≠ b) : a ≠ d ∨ a ≠ f ∨ c ≠ f ∨ c ≠ b := by
  by_cases u : a = f
  · by_cases v : c = f
    · exact Or.inr (Or.inr (Or.inr (by rw [v, ← u]; exact h)))
    · exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inl u)

theorem split (h y z : ℕ) (different : h≠y ∨ h=0) :
    h=0 ∨ (h>0 ∧ z<h) ∨ (0<h ∧ h≤z ∧ y<z) ∨
    (0<h ∧ h<y) := by omega

#print axioms distinct
#print axioms split
end Pebbling.SixBypass
