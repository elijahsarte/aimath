import Mathlib.Data.Finset.Card

/- OpenAI Codex. Obstructions on disjoint sets of detours. -/
namespace Pebbling.DistantPair
open Finset

theorem count {V : Type*} [DecidableEq V] (A B H : Finset V)
    (a : 4≤A.card) (b : 4≤B.card) (apart : Disjoint A B)
    (inside : A ∪ B ⊆ H) : 8≤H.card := by
  have h := card_le_card inside
  rw [card_union_of_disjoint apart] at h
  omega

theorem price (h E H s L : ℕ) (many : 2≤E)
    (obstructions : 1+E+H+8≤h) (distance : L≤5)
    : 8+L-s≤h+2 := by omega

theorem short (h s L : ℕ) (vacancies : 9≤h)
    (length : L≤3) : 8+L-s≤h+2 := by omega

#print axioms count
#print axioms price
#print axioms short
end Pebbling.DistantPair
