import Clique

/-! The original Lemke square, with the zero-based version of the
Pulaj–Wood–Yerger vertex labels. -/

namespace Pebbling

open SimpleGraph

def originalLemkeEdges : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0),
   (2, 5), (2, 7), (3, 6), (4, 6), (4, 7), (6, 7)]

private theorem originalLemke_no_loops :
    ∀ x : Fin 8, (x, x) ∉ originalLemkeEdges := by decide

def originalLemke : SimpleGraph (Fin 8) where
  Adj x y := (x, y) ∈ originalLemkeEdges ∨ (y, x) ∈ originalLemkeEdges
  symm := ⟨by intro x y h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro x h
    exact h.elim (originalLemke_no_loops x) (originalLemke_no_loops x)⟩

def originalLemkeSquare : SimpleGraph (Fin 8 × Fin 8) :=
  originalLemke □ originalLemke

theorem original_square_order_lower {p : ℕ} (h : Sufficient originalLemkeSquare p) : 64 ≤ p := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using order_le_sufficient h

theorem original_square_target :
    HasPebblingNumber originalLemkeSquare 64 ↔ Sufficient originalLemkeSquare 64 := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact fun _ sufficient => original_square_order_lower sufficient

end Pebbling
