import UnequalCrown
namespace Pebbling
open SimpleGraph Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem crown_plus_old (large : 5 ≤ Fintype.card I) (t : Bool × I) :
    OddPartner (unequalCrown I J) (.inl t) (Fintype.card (CrownPlus I J)) := by
  have card : (univ.erase t.2).card + 1 = Fintype.card I := by
    simpa only [card_univ] using card_erase_add_one (mem_univ t.2)
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (univ.erase t.2).card by omega)
  have ti := (mem_erase.mp hi).1.symm
  have tj := (mem_erase.mp hj).1.symm
  let S := ({(false,i),(true,j)} : Finset (Bool × I))ᶜ
  let A := univ.erase i
  let l : A → I := Subtype.val
  let r : A → I := fun z => Equiv.swap i j z.val
  have cross (a b : A) (e : l a = r b) : a = b := by
    have ai := (mem_erase.mp a.property).1
    have bi := (mem_erase.mp b.property).1
    change a.val = Equiv.swap i j b.val at e
    by_cases bj : b.val = j
    · rw [bj,Equiv.swap_apply_right] at e
      exact (ai e).elim
    rw [Equiv.swap_apply_of_ne_of_ne bi bj] at e
    exact Subtype.ext e
  have left (a : A) : (false,l a) ∈ S := by simp [S,l,(mem_erase.mp a.property).1]
  have right (a : A) : (true,r a) ∈ S := by
    have ne : r a ≠ j := fun e => (mem_erase.mp a.property).1
      ((Equiv.swap i j).injective (e.trans (Equiv.swap_apply_left i j).symm))
    simp [S,ne]
  have size : S.card = 2*Fintype.card A := by
    unfold S
    rw [card_compl]
    simp [A]
    omega
  have ht : t ∈ S := by
    rcases t with ⟨b,x⟩
    change x ≠ i at ti
    change x ≠ j at tj
    simp [S,ti,tj]
  have small : 4 ≤ Fintype.card A := by simp [A]; omega
  have core : OddPartner ((crown I).induce (S : Set (Bool × I))) ⟨t,ht⟩ (Fintype.card S) := by
    intro V ft de G x p base
    exact crown_embed l r Subtype.val_injective ((Equiv.swap i j).injective.comp
      Subtype.val_injective) cross S left right size (crown_partner small) ⟨t,ht⟩ base
  let Y := S.image (Sum.inl : Bool × I → CrownPlus I J)
  have out (z : Bool × I) : Sum.inl z ∉ Y ↔ z = (false,i) ∨ z = (true,j) := by
    simp [Y,S]
    tauto
  apply extra_core S t ht core
  · intro z hz far
    have off := mem_compl.mp hz
    rcases z with z|z
    · rcases (out z).mp off with rfl|rfl
      · have eq : t.1 = false := by
          by_contra ne
          exact far ⟨Ne.symm ne,Ne.symm ti⟩
        exact ⟨.inl (true,j),mem_compl.mpr ((out _).mpr (Or.inr rfl)),
          ⟨Bool.false_ne_true,ij⟩,⟨by simp [eq],Ne.symm tj⟩⟩
      have eq : t.1 = true := by
        by_contra ne
        exact far ⟨Ne.symm ne,Ne.symm tj⟩
      exact ⟨.inl (false,i),mem_compl.mpr ((out _).mpr (Or.inl rfl)),
        ⟨Ne.symm Bool.false_ne_true,ij.symm⟩,⟨by simp [eq],Ne.symm ti⟩⟩
    have ne : t.1 ≠ true := far
    exact ⟨.inl (true,j),mem_compl.mpr ((out _).mpr (Or.inr rfl)),rfl,⟨Ne.symm ne,Ne.symm tj⟩⟩
  intro z hz
  rcases z with z|z
  · rcases (out z).mp hz with rfl|rfl
    · exact ⟨(true,t.2),by simp [S,tj],⟨Bool.false_ne_true,Ne.symm ti⟩⟩
    exact ⟨(false,t.2),by simp [S,ti],⟨Ne.symm Bool.false_ne_true,Ne.symm tj⟩⟩
  exact ⟨(true,t.2),by simp [S,tj],rfl⟩

omit [Fintype J] [DecidableEq J] in
theorem crown_plus_new (large : 5 ≤ Fintype.card I) (t : J) :
    TwoWays (unequalCrown I J) (.inr t) := by
  intro z _ far
  have choose (x : I) : ∃ i j : I, i ≠ j ∧ i ≠ x ∧ j ≠ x := by
    have c : (univ.erase x).card + 1 = Fintype.card I := by
      simpa only [card_univ] using card_erase_add_one (mem_univ x)
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (univ.erase x).card by omega)
    exact ⟨i,j,ij,(mem_erase.mp hi).1,(mem_erase.mp hj).1⟩
  rcases z with ⟨b,x⟩|y
  · obtain ⟨i,j,ij,ix,jx⟩ := choose x
    have ne : b ≠ true := far
    exact ⟨.inl (true,i),.inl (true,j),by simp [ij],rfl,rfl,⟨Ne.symm ne,ix⟩,⟨Ne.symm ne,jx⟩⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨i,j,ij,_,_⟩ := choose x
  exact ⟨.inl (true,i),.inl (true,j),by simp [ij],rfl,rfl,rfl,rfl⟩

theorem unequal_crown_partner (large : 5 ≤ Fintype.card I) (t : CrownPlus I J) :
    OddPartner (unequalCrown I J) t (Fintype.card (CrownPlus I J)) := by
  intro V ft de G x p base
  rcases t with t|t
  · exact crown_plus_old large t base
  have chain : ExteriorChain 0 (unequalCrown I J) (.inr t) := crown_plus_new large t
  exact chain.partner base

theorem unequal_crown_exact (large : 5 ≤ Fintype.card I) :
    HasPebblingNumber (unequalCrown I J) (2*Fintype.card I + Fintype.card J) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [show 2*Fintype.card I + Fintype.card J = Fintype.card (CrownPlus I J) by simp [CrownPlus]]
  constructor
  · intro C big t
    exact (OddPartner.self_bound (unequal_crown_partner large t)).one C big
  exact fun _ h => order_le_sufficient h

theorem unequal_crown_graham {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : ℕ} (large : 5 ≤ Fintype.card I)
    (base : ∀ r, OddBound G r p) :
    Sufficient (G □ unequalCrown I J) (p*(2*Fintype.card I+Fintype.card J)) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact OddPartner.graham (unequal_crown_partner large) base (unequal_crown_exact large)

end Pebbling
#print axioms Pebbling.unequal_crown_partner
#print axioms Pebbling.unequal_crown_exact
#print axioms Pebbling.unequal_crown_graham
