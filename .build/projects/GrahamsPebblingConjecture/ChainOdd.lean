import ExteriorSplit
import ExteriorChain
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p q : ℕ}

omit [Fintype I] in
theorem core_odd_lift (S : Finset I) (T : S)
    (solve : ∀ D : Config (V × S), q < ceilingMass D →
      Produces (G □ H.induce (S : Set I)) D (pile (r,T) 2))
    (C : Config (V × I)) (big : q < ∑ i ∈ S,layerCost C i) :
    Produces (G □ H) C (pile (r,T.val) 2) := by
  let f : (G □ H.induce (S : Set I)) →g (G □ H) := {
    toFun := fun z => (z.1,z.2.val)
    map_rel' := by
      rintro ⟨x,i⟩ ⟨y,j⟩ (e|e)
      · exact Or.inl ⟨e.1,congrArg Subtype.val e.2⟩
      exact Or.inr ⟨e.1,e.2⟩ }
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    change (x,i.val) = (y,j.val) at e
    exact Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)
  have total : ceilingMass (C ∘ f) = ∑ i ∈ S, layerCost C i := by
    unfold ceilingMass
    rw [Fintype.sum_prod_type,sum_comm]
    exact Finset.sum_attach S (layerCost C)
  have hit := (solve (C ∘ f) (by rwa [total])).map f
  rw [push_pile] at hit
  refine (Produces.of_le ?_).trans hit
  intro z
  simp only [pushConfig,Finset.sum_apply,pile]
  by_cases hz : ∃ y, f y = z
  · obtain ⟨y,rfl⟩ := hz
    simp only [inj.eq_iff,sum_ite_eq,mem_univ,ite_true]
    exact le_rfl
  push Not at hz
  simp [Ne.symm (hz _)]

theorem exterior_odd (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (S : Finset I) (ht : t ∈ S) (via : BranchVia H t Sᶜ)
    (reach : ∀ i ∉ S, ∃ j ∈ S, H.Adj i j)
    (core : ∀ D : Config (V × S), q ≤ ∑ x,D x →
      Solvable (G □ H.induce (S : Set I)) D (r,⟨t,ht⟩))
    (odd : ∀ D : Config (V × S), q < ceilingMass D →
      Produces (G □ H.induce (S : Set I)) D (pile (r,⟨t,ht⟩) 2))
    (C : Config (V × I)) (big : q + Sᶜ.card*p < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  by_cases high : q < ∑ i ∈ S,layerCost C i
  · exact core_odd_lift S ⟨t,ht⟩ odd C high
  obtain ⟨D,R,sub,size,surplus⟩ := exterior_split C S (order_le_rooted_sufficient r base)
    (le_of_not_gt high) big
  have first : Solvable (G □ H) D (r,t) := by
    have pick (i : I) : ∃ j : S, i ∉ S → H.Adj i j.val := by
      by_cases hi : i ∈ S
      · exact ⟨⟨t,ht⟩,fun h => (h hi).elim⟩
      obtain ⟨j,hj,e⟩ := reach i hi
      exact ⟨⟨j,hj⟩,fun _ => e⟩
    choose g ok using pick
    by_contra no
    exact (lt_irrefl _) (omitted_layer_cost_of_unsolved G H S g r ⟨t,ht⟩ D _ _ size ok core no)
  have second : Solvable (G □ H) R (r,t) := by
    by_contra no
    exact (not_le_of_gt surplus) (exterior_cost base two _ via R no)
  have both := first.add second
  rw [unit_pair] at both
  exact (Produces.of_le sub).trans both

theorem ExteriorChain.odd {k : ℕ} (chain : ExteriorChain k H t)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (big : Fintype.card I*p < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  induction k generalizing I with
  | zero => exact two_ways_odd base two chain C big
  | succ k ih =>
    rw [ExteriorChain] at chain
    obtain ⟨S,ht,via,reach,core⟩ := chain
    apply exterior_odd base two S ht via reach (core.product base two) (ih core) C
    rw [Fintype.card_coe,← add_mul,add_comm S.card,card_compl_add_card]
    exact big
end Pebbling
#print axioms Pebbling.exterior_odd
#print axioms Pebbling.ExteriorChain.odd
