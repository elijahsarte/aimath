import CrossCycleCore
namespace Pebbling
open SimpleGraph Finset
variable {I : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I} [DecidableRel H.Adj]
  {t z : I}

theorem CrossLayers.keep (f : CrossLayers H t z) {b a d : I}
    (hb : b ∈ f.B) (ha : a ∈ f.A) (hd : d ∈ f.A)
    (ad : a ≠ d) (ba : H.Adj b a) (bd : H.Adj b d)
    (star : ∀ i ∈ f.B.erase b, H.Adj i b) :
    CrossCore H t (insert z ((f.A \ {a,d}) ∪ f.B.erase b)) := by
  let X := insert z ((f.A \ {a,d}) ∪ f.B.erase b)
  have clean (x : I) (hx : x ∈ f.A) : x ≠ z ∧ x ∉ f.B := by
    have := f.members x
    simp only [hx,ite_true] at this
    split_ifs at this <;> grind
  have keep (x : I) (hx : x ∈ f.A) (inP : x ∈ ({a,d} : Finset I)) : x ∈ Xᶜ := by
    obtain ⟨nz,nb⟩ := clean x hx
    simp only [X,mem_compl,mem_insert,mem_union,mem_sdiff,mem_erase]
    rw [mem_insert] at inP
    tauto
  have tb : t ∈ Xᶜ := by
    have := f.members t
    simp only [ite_true] at this
    simp only [X,mem_compl,mem_insert,mem_union,mem_sdiff,mem_erase]
    split_ifs at this <;> grind
  have bb : b ∈ Xᶜ := by
    have nb : b ∉ f.A := fun m => (clean b m).2 hb
    simp [X,nb,(f.far b hb).ne.symm]
  refine ⟨tb,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨b,bb,f.far b hb⟩
    rcases mem_union.mp hi with hi|hi
    · exact ⟨t,tb,f.near i (mem_sdiff.mp hi).1⟩
    exact ⟨b,bb,star i hi⟩
  intro i ne no
  have eq : i.val = b := by
    have nt : t ≠ i.val := fun e => ne (Subtype.ext e.symm)
    have na : i.val ∉ f.A := fun m => no (f.near _ m)
    have outside := mem_compl.mp i.property
    have nz : z ≠ i.val := fun e => outside (mem_insert.mpr (.inl e.symm))
    have mb : i.val ∈ f.B := by
      by_contra nb
      have := f.members i.val
      simp [nt,nz,na,nb] at this
    by_contra diff
    exact outside (mem_insert.mpr (.inr (mem_union.mpr (.inr (mem_erase.mpr ⟨diff,mb⟩)))))
  refine ⟨⟨a,keep a ha (by simp)⟩,⟨d,keep d hd (by simp)⟩,
    fun e => ad (congrArg Subtype.val e),(f.near a ha).symm,(f.near d hd).symm,?_,?_⟩
  · change H.Adj a i.val
    rw [eq]; exact ba.symm
  change H.Adj d i.val
  rw [eq]; exact bd.symm
end Pebbling
#print axioms Pebbling.CrossLayers.keep
