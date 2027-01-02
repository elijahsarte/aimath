import Mathlib.Data.Finset.Card

/- OpenAI Codex. The two disjoint lists leave room for at least two own exits. -/
namespace Pebbling.ExitThreshold
open Finset

theorem width {V : Type*} [DecidableEq V] (A B E U : Finset V)
    (ab : Disjoint A B) (ae : Disjoint (A ∪ B) E)
    (inside : (A ∪ B) ∪ E ⊆ U) (a : 4≤A.card) (b : 4≤B.card) :
    8 + E.card ≤ U.card := by
  have h := card_le_card inside
  rw [card_union_of_disjoint ae,card_union_of_disjoint ab] at h
  omega

theorem common {V : Type*} [DecidableEq V] (A B E U : Finset V)
    (ae : Disjoint (A ∪ B) E) (inside : (A ∪ B) ∪ E ⊆ U)
    (a : 4≤A.card) (b : 4≤B.card) (many : 2≤E.card) (small : U.card≤9) :
    ∃ x, x ∈ A ∧ x ∈ B := by
  by_contra bad
  have ab : Disjoint A B := disjoint_left.mpr (fun {x} ha hb => bad ⟨x,ha,hb⟩)
  have := width A B E U ab ae inside a b
  omega

theorem boundary (H E U : ℕ) (base : 2+H ≤ E)
    (degree : 8+E ≤ U) (small : U≤10) :
    H=0 ∧ E=2 ∧ U=10 := by omega

theorem path_price (h E H L s : ℕ)
    (many : H+2≤E) (holes : 9+E+H≤h) (short : L≤6+2*H)
    (reserve : 10+E+H≤h ∨ s=1) :
    8+L-s ≤ h+2 := by omega

#print axioms width
#print axioms common
#print axioms boundary
#print axioms path_price
end Pebbling.ExitThreshold
