import Mathlib.Data.Finset.Card

/- OpenAI Codex. Packing packets on nonexit rows. -/
namespace Pebbling.ExitRows
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def Packet (R : I → Finset V) (S : Finset I) (H : Finset V)
    (used : Finset I) (extra : Finset V) : Prop :=
  (∃ i ∈ S, ∃ v ∈ R i, v ∉ H ∧ used = {i} ∧ extra = {v}) ∨
  (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (R i ∩ R j).Nonempty ∧ used = {i,j} ∧ extra = ∅)

theorem pack (R : I → Finset V) (S : Finset I) (H : Finset V)
    (live : ∀ i ∈ S, (R i).Nonempty) (count : H.card < S.card) :
    ∃ U E, Packet R S H U E := by
  classical
  by_contra bad
  obtain ⟨i₀,h₀⟩ := card_pos.mp (show 0 < S.card by omega)
  let f : I → V := fun i => if hi : i ∈ S then (live i hi).choose else
    (live i₀ h₀).choose
  have hf (i) (hi : i ∈ S) : f i ∈ R i := by
    simp [f,hi,(live i hi).choose_spec]
  have sub : S.image f ⊆ H := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_contra h
    exact bad ⟨_,_,Or.inl ⟨i,hi,f i,hf i hi,h,rfl,rfl⟩⟩
  have inj : Set.InjOn f S := by
    intro i hi j hj he
    by_contra h
    exact bad ⟨_,_,Or.inr ⟨i,hi,j,hj,h,⟨f i,mem_inter.mpr
      ⟨hf i hi,he.symm ▸ hf j hj⟩⟩,rfl,rfl⟩⟩
  exact count.not_ge ((card_image_of_injOn inj) ▸ card_le_card sub)

theorem double_pack (R : I → Finset V) (S : Finset I) (H : Finset V)
    (live : ∀ i ∈ S, (R i).Nonempty) (count : H.card+2 < S.card) :
    ∃ U E U' E', Packet R S H U E ∧ Packet R S H U' E' ∧
      Disjoint U U' ∧ Disjoint E E' := by
  obtain ⟨U,E,p⟩ := pack R S H live (by omega)
  have small : U.card+E.card ≤ 2 := by
    rcases p with ⟨i,_,v,_,_,rfl,rfl⟩|⟨i,_,j,_,h,_,rfl,rfl⟩
    · simp
    · simp [h]
  have room : (H ∪ E).card < (S \ U).card := by
    have := card_union_le H E
    have hs : S.card ≤ (S \ U).card + U.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨U',E',p'⟩ := pack R (S \ U) (H ∪ E)
    (fun i hi => live i (mem_sdiff.mp hi).1) room
  refine ⟨U,E,U',E',p,?_⟩
  rcases p' with ⟨i,hi,v,hv,h,rfl,rfl⟩|⟨i,hi,j,hj,h,meet,rfl,rfl⟩
  · simp only [mem_sdiff,mem_union,not_or] at hi h
    exact ⟨Or.inl ⟨i,hi.1,v,hv,h.1,rfl,rfl⟩,by simp [hi.2],by simp [h.2]⟩
  · simp only [mem_sdiff] at hi hj
    exact ⟨Or.inr ⟨i,hi.1,j,hj.1,h,meet,rfl,rfl⟩,by simp [hi.2,hj.2],by simp⟩

#print axioms pack
#print axioms double_pack
end Pebbling.ExitRows
