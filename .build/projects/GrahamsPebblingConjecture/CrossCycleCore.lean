import CrossLong
namespace Pebbling
open SimpleGraph Finset
variable {I : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I} [DecidableRel H.Adj]
  {t z : I}

theorem CrossLayers.members (f : CrossLayers H t z) (i : I) :
    1 = (if t=i then 1 else 0) + (if z=i then 1 else 0) +
      (if i ∈ f.A then 1 else 0) + (if i ∈ f.B then 1 else 0 : ℕ) := by
  simpa [pile] using f.split (pile i 1)

theorem CrossLayers.first (f : CrossLayers H t z) : CrossCore H t {z} := by
  have tz : t ≠ z := by
    have := f.members t
    by_contra e
    simp [e] at this; omega
  refine ⟨by simp [tz],?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < f.B.card by have := f.wide; omega)
    have edge := f.far j hj
    rw [mem_singleton.mp hi]
    exact ⟨j,by simp [edge.ne.symm],edge⟩
  intro i ne no
  have ti : t ≠ i.val := fun e => ne (Subtype.ext e.symm)
  have zi : z ≠ i.val := by simpa [eq_comm] using i.property
  have na : i.val ∉ f.A := fun ha => no (f.near _ ha)
  have mb : i.val ∈ f.B := by
    have := f.members i.val
    by_contra nb
    simp [ti,zi,na,nb] at this
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (f.two _ mb)
  have inside (x) (hx : x ∈ f.A.filter (H.Adj i.val)) : x ∈ ({z} : Finset I)ᶜ := by
    have := f.members x
    have ax := (mem_filter.mp hx).1
    simp only [mem_compl,mem_singleton]
    intro eq
    simp [eq,show z ∈ f.A from eq ▸ ax] at this; omega
  exact ⟨⟨a,inside a ha⟩,⟨b,inside b hb⟩,fun eq => ab (congrArg Subtype.val eq),
    (f.near _ (mem_filter.mp ha).1).symm,(f.near _ (mem_filter.mp hb).1).symm,
    (mem_filter.mp ha).2.symm,(mem_filter.mp hb).2.symm⟩

end Pebbling
#print axioms Pebbling.CrossLayers.first
