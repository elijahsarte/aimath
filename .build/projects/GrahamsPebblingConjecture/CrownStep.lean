import CrownCube
namespace Pebbling
open SimpleGraph Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem crown_embed (l r : I → J) (li : Function.Injective l) (ri : Function.Injective r)
    (cross : ∀ i j, l i = r j → i = j) (S : Finset (Bool × J))
    (left : ∀ i, (false,l i) ∈ S) (right : ∀ i, (true,r i) ∈ S)
    (size : S.card = 2*Fintype.card I)
    (cert : ∀ t, OddPartner (crown I) t (Fintype.card (Bool × I))) :
    ∀ t : S, OddPartner ((crown J).induce (S : Set (Bool × J))) t (Fintype.card S) := by
  let f : crown I →g (crown J).induce (S : Set (Bool × J)) := {
    toFun := fun z => if z.1 then ⟨(true,r z.2),right _⟩ else ⟨(false,l z.2),left _⟩
    map_rel' := by
      rintro ⟨a,i⟩ ⟨b,j⟩ ⟨ab,ij⟩
      change a ≠ b at ab
      change i ≠ j at ij
      cases a <;> cases b
      · exact (ab rfl).elim
      · exact ⟨Bool.false_ne_true,fun h => ij (cross i j h)⟩
      · exact ⟨(Ne.symm Bool.false_ne_true),fun h => ij (cross j i (Eq.symm h)).symm⟩
      exact (ab rfl).elim }
  have inj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have h := congrArg Subtype.val e
    cases a <;> cases b <;> simp [f,li.eq_iff,ri.eq_iff] at h ⊢ <;> assumption
  have card : Fintype.card (Bool × I) = Fintype.card S := by simp [size]
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩
  intro t
  obtain ⟨z,rfl⟩ := bij.2 t
  rw [← card]
  intro V ft de G x p base
  exact OddPartner.map (cert z) f bij base

theorem crown_step (i j : I) (ij : i ≠ j) (large : 4 ≤ Fintype.card I)
    (cert : ∀ t, OddPartner (crown ↥(univ.erase i)) t
      (Fintype.card (Bool × ↥(univ.erase i))))
    (t : Bool × I) (ti : t.2 ≠ i) (tj : t.2 ≠ j) :
    OddPartner (crown I) t (Fintype.card (Bool × I)) := by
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
  apply OddPartner.extend_order S ht
  · intro z hz far
    simp only [S,compl_compl,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · have eq : t.1 = false := by
        by_contra ne
        exact far ⟨Ne.symm ne,Ne.symm ti⟩
      exact ⟨(true,j),by simp [S],⟨Bool.false_ne_true,ij⟩,⟨by simp [eq],Ne.symm tj⟩⟩
    have eq : t.1 = true := by
      by_contra ne
      exact far ⟨Ne.symm ne,Ne.symm tj⟩
    exact ⟨(false,i),by simp [S],⟨(Ne.symm Bool.false_ne_true),ij.symm⟩,⟨by simp [eq],Ne.symm ti⟩⟩
  · intro z hz
    simp only [S,mem_compl,not_not,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨(true,t.2),by simp [S,tj],⟨Bool.false_ne_true,Ne.symm ti⟩⟩
    exact ⟨(false,t.2),by simp [S,ti],⟨(Ne.symm Bool.false_ne_true),Ne.symm tj⟩⟩
  intro V ft de G x p base
  exact crown_embed l r Subtype.val_injective ((Equiv.swap i j).injective.comp
    Subtype.val_injective) cross S left right size cert ⟨t,ht⟩ base
end Pebbling
#print axioms Pebbling.crown_step
