import Mathlib.Data.Finset.Card

/- OpenAI Codex. The abstract star-cover step for shared intermediates. -/
namespace Pebbling.PairCover
open Finset

theorem star {V : Type*} (donor exit : V → Prop)
    (single : ∀ a b c, donor a → donor b → exit c → a ≠ c → b ≠ c → a = b)
    (a : V) (ha : donor a) :
    ∀ u v, donor u → exit v → u ≠ v → u = a ∨ v = a := by
  intro u v hu hv h
  by_cases eq : a = v
  · exact Or.inr eq.symm
  exact Or.inl (single u a v hu ha hv h eq)

theorem uncovered {V Y : Type*} [DecidableEq V]
    (X : Finset V) (H : Finset Y) (center : Y → V)
    (many : H.card+2 ≤ X.card) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      ∀ y ∈ H, u ≠ center y ∧ v ≠ center y := by
  let S := H.image center
  have small : S.card ≤ H.card := card_image_le
  have bound := le_card_sdiff S X
  have two : 1 < (X \ S).card := by omega
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp two
  obtain ⟨ux, un⟩ := mem_sdiff.mp hu
  obtain ⟨vx, vn⟩ := mem_sdiff.mp hv
  exact ⟨u, ux, v, vx, ne, fun y hy =>
    ⟨fun e => un (mem_image.mpr ⟨y,hy,e.symm⟩),
     fun e => vn (mem_image.mpr ⟨y,hy,e.symm⟩)⟩⟩

#print axioms star
#print axioms uncovered
end Pebbling.PairCover
