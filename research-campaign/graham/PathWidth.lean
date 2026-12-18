import Mathlib.Data.Finset.Card

/- OpenAI Codex. Disjoint interiors for different sources, even for repeated rows. -/
namespace Pebbling.PathWidth
open Finset
variable {U V : Type*} [DecidableEq U] [DecidableEq V]

def Wide (E : Finset (U × V)) : Prop :=
  2 ≤ (E.image Prod.fst).card ∧ 2 ≤ (E.image Prod.snd).card

theorem matching (E : Finset (U × V)) (h : Wide E) :
    ∃ a ∈ E, ∃ b ∈ E, a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h.1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  by_cases same : a.2 = b.2
  · obtain ⟨k,hk,l,hl,diff⟩ := one_lt_card.mp h.2
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hl
    obtain ⟨e,he,de⟩ : ∃ e ∈ E, a.2 ≠ e.2 := by
      by_cases ac : a.2 = c.2
      · exact ⟨d,hd,ac.symm ▸ diff⟩
      · exact ⟨c,hc,ac⟩
    by_cases ae : a.1 = e.1
    · exact ⟨b,hb,e,he,fun h => ne (ae.trans h.symm),same ▸ de⟩
    · exact ⟨a,ha,e,he,ae,de⟩
  exact ⟨a,ha,b,hb,ne,same⟩

theorem two_sources (E F : Finset (U × V)) (h : Wide E)
    (width : 5 ≤ (F.image Prod.fst).card + (F.image Prod.snd).card) :
    ∃ a ∈ E, ∃ b ∈ F, a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨a,ha,b,hb,x,y⟩ := matching E h
  by_contra! bad
  have left : F.image Prod.fst ⊆ {a.1,b.1} := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    simp only [mem_insert,mem_singleton]
    by_contra! n
    exact y ((bad a ha c hc (Ne.symm n.1)).trans (bad b hb c hc (Ne.symm n.2)).symm)
  have right : F.image Prod.snd ⊆ {a.2,b.2} := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    simp only [mem_insert,mem_singleton]
    by_cases e : a.1 = c.1
    · exact Or.inr (bad b hb c hc (fun f => x (e.trans f.symm))).symm
    exact Or.inl (bad a ha c hc e).symm
  have l := card_le_card left
  have r := card_le_card right
  simp [x,y] at l r
  omega

#print axioms matching
#print axioms two_sources
end Pebbling.PathWidth
