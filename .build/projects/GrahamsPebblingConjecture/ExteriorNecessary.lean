import ForcedExterior
namespace Pebbling
open Finset SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]
    {H : SimpleGraph I} {t : I}

theorem exterior_necessary (S : Finset I) (ht : t ∈ S)
    (via : ∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t)
    (reach : ∀ i ∉ S, ∃ j ∈ S, H.Adj i j)
    (ways : TwoWays (H.induce (S : Set I)) ⟨t,ht⟩) :
    ExteriorTest H t (forcedExits H t) := by
  classical
  have pair (i) (hi : i ∈ S) (ne : i ≠ t) (far : ¬ H.Adj i t) :
      ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i := by
    obtain ⟨a,b,d,x,y,u,v⟩ := ways ⟨i,hi⟩ (fun e => ne (congrArg Subtype.val e)) far
    exact ⟨a,b,a.property,b.property,fun e => d (Subtype.ext e),x,y,u,v⟩
  have keep (a) (ha : a ∈ S) : a ∉ forcedExits H t := by
    unfold forcedExits
    intro h
    obtain ⟨i,ne,far,_,_,only⟩ := (mem_filter.mp h).2
    by_cases hi : i ∈ S
    · obtain ⟨b,c,_,_,d,x,y,u,v⟩ := pair i hi ne far
      exact d ((only b u.symm x.symm).symm.trans (only c v.symm y.symm))
    obtain ⟨w,hw,e,f⟩ := via i (mem_compl.mpr hi) far
    exact mem_compl.mp hw (only w e f ▸ ha)
  intro i ne far
  by_cases hi : i ∈ S
  · obtain ⟨a,b,ha,_,_,x,_,u,_⟩ := pair i hi ne far
    exact ⟨⟨a,u.symm,x.symm⟩,Or.inl ⟨a,keep a ha,u.symm,x.symm⟩⟩
  obtain ⟨w,_,e,f⟩ := via i (mem_compl.mpr hi) far
  refine ⟨⟨w,e,f⟩,?_⟩
  obtain ⟨j,hj,edge⟩ := reach i hi
  by_cases near : H.Adj j t
  · exact Or.inl ⟨j,keep j hj,edge,near⟩
  have jt : j ≠ t := fun eq => far (eq ▸ edge)
  obtain ⟨a,b,ha,hb,d,x,y,u,v⟩ := pair j hj jt near
  exact Or.inr ⟨j,near,edge,a,b,keep a ha,keep b hb,d,x,y,u,v⟩

theorem exterior_iff :
    ExteriorTest H t (forcedExits H t) ↔
    ∃ (S : Finset I) (ht : t ∈ S),
      (∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t) ∧
      (∀ i ∉ S, ∃ j ∈ S, H.Adj i j) ∧ TwoWays (H.induce (S : Set I)) ⟨t,ht⟩ := by
  refine ⟨forced_core,?_⟩
  rintro ⟨S,ht,via,reach,ways⟩
  exact exterior_necessary S ht via reach ways

end Pebbling
#print axioms Pebbling.exterior_necessary
#print axioms Pebbling.exterior_iff
