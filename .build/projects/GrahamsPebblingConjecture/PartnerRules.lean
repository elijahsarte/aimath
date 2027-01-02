import OddPartner
import TreeTransfer
namespace Pebbling
open SimpleGraph Finset
universe u
variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {H : SimpleGraph I} {K : SimpleGraph J} {t : I} {p : ℕ}

theorem OddPartner.map (h : OddPartner H t p) (f : H →g K) (bij : Function.Bijective f) :
    OddPartner K (f t) p := by
  intro V ft de G r q base
  let g : (G □ H) →g (G □ K) := {
    toFun := fun z => (z.1,f z.2)
    map_rel' := by
      rintro ⟨x,i⟩ ⟨y,j⟩ (e|e)
      · exact Or.inl ⟨e.1,congrArg f e.2⟩
      exact Or.inr ⟨f.map_rel e.1,e.2⟩ }
  apply (h base).map g
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    change (x,f i) = (y,f j) at e
    exact Prod.ext (Prod.mk.inj e).1 (bij.1 (Prod.mk.inj e).2)
  rintro ⟨x,j⟩
  obtain ⟨i,rfl⟩ := bij.2 j
  exact ⟨(x,i),rfl⟩

theorem OddPartner.extend (S : Finset I) (ht : t ∈ S)
    (via : BranchVia H t Sᶜ)
    (reach : ∀ i ∉ S, ∃ j ∈ S, H.Adj i j)
    (core : OddPartner (H.induce (S : Set I)) ⟨t,ht⟩ p) :
    OddPartner H t (p+Sᶜ.card) := by
  intro V ft de G r q base
  have h := core base
  rw [mul_add,mul_comm q (Sᶜ.card)]
  exact ⟨exterior_transfer base.one base.two S ht via reach h.one,
    exterior_odd base.one base.two S ht via reach h.one h.two⟩

theorem OddPartner.extend_order (S : Finset I) (ht : t ∈ S)
    (via : BranchVia H t Sᶜ)
    (reach : ∀ i ∉ S, ∃ j ∈ S, H.Adj i j)
    (core : OddPartner (H.induce (S : Set I)) ⟨t,ht⟩ (Fintype.card S)) :
    OddPartner H t (Fintype.card I) := by
  have h : OddPartner H t (Fintype.card S+Sᶜ.card) := OddPartner.extend S ht via reach core
  rwa [Fintype.card_coe,add_comm,card_compl_add_card] at h

theorem RootTree.Layout.partner {T : RootTree.Shape} (l : RootTree.Layout H T t)
    (cover : ∀ w, RootTree.copies l w = 1) : OddPartner H t (RootTree.waste T+1) := by
  intro V ft de G r q base
  refine ⟨?_,RootTree.transfer_odd base.one base.two l cover⟩
  intro C high
  exact RootTree.transfer_demand base.one base.two l cover C 0 (by simpa using high)

theorem OddPartner.self_bound (h : OddPartner H t p) : OddBound H t p := by
  let U := ULift.{u} Unit
  let F : SimpleGraph U := ⊥
  let x : U := ULift.up ()
  have uniq : ∀ z : U, z = x := fun z => Subsingleton.elim _ _
  have b : OddBound F x 1 := by
    constructor
    · intro C high
      rw [Fintype.sum_eq_single x (fun z hz => (hz (uniq z)).elim)] at high
      apply Produces.of_le
      intro z
      rw [uniq z]
      simpa [pile] using high
    intro C high
    unfold ceilingMass at high
    rw [Fintype.sum_eq_single x (fun z hz => (hz (uniq z)).elim)] at high
    apply Produces.of_le
    intro z
    rw [uniq z]
    simp [pile]
    omega
  let f : (F □ H) →g H := {
    toFun := Prod.snd
    map_rel' := by
      rintro _ _ (e|e)
      · exact False.elim e.1
      exact e.1 }
  have bij : Function.Bijective f := by
    exact ⟨fun a b eq => Prod.ext (Subsingleton.elim _ _) eq,fun i => ⟨(x,i),rfl⟩⟩
  have go := (h b).map f bij
  rw [one_mul] at go
  exact go

end Pebbling
#print axioms Pebbling.OddPartner.extend
#print axioms Pebbling.RootTree.Layout.partner
#print axioms Pebbling.OddPartner.self_bound
