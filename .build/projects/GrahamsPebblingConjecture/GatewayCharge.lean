import GatewayProduct

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {r : V} {p : ℕ}

omit [Fintype I] in
theorem edge_prism_double {H : SimpleGraph I} {T D : Config V} {i t : I} (hi : H.Adj i t)
    (hit : Produces (withClique G Bool) (prismStock T D) (pile (r,false) 2)) :
    Produces (G □ H) (layer t T + layer i D) (pile (r,t) 2) := by
  let f : withClique G Bool →g (G □ H) := {
    toFun := fun z => (z.1, if z.2 then i else t)
    map_rel' := by
      rintro ⟨x,b⟩ ⟨y,c⟩ (h|h)
      · exact Or.inl ⟨h.1,congrArg (fun q : Bool => if q then i else t) h.2⟩
      · apply Or.inr
        refine ⟨?_,h.2⟩
        have ne : b ≠ c := (top_adj b c).mp h.1
        cases b <;> cases c <;> simp_all [hi.symm] }
  have source : pushConfig f (prismStock T D) = layer t T + layer i D := by
    ext ⟨x,l⟩
    simp [pushConfig,Fintype.sum_prod_type,Finset.sum_apply,prismStock,pile,layer,
      f,Prod.ext_iff,sum_add_distrib]
    by_cases a : l = i <;> by_cases b : l = t <;> simp_all [add_comm]
  have h := hit.map f
  rw [source,push_pile] at h
  exact h

omit [Fintype I] in
theorem gateway_charge {H : SimpleGraph I} {i j t : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t))
    (ij : H.Adj i j) (jt : H.Adj j t) :
    layerCost C i + layerCost C j ≤ 2*p := by
  by_contra! high
  let B := prismStock (fiberAt C j) (fiberAt C i)
  have total : ceilingMass B = layerCost C i + layerCost C j := by
    simp [B,ceilingMass,prismStock,layerCost,fiberAt,Fintype.sum_prod_type,sum_add_distrib,add_comm]
  have pair := odd_clique base two B false (by rw [total,Fintype.card_bool]; exact high)
  have route := edge_prism_double ij pair
  exact fail (((Produces.of_le (distinct_supply C ij.ne.symm)).trans route).trans
    (Produces.move (boxProd_adj_right.mpr jt)))

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem charged_sum (F : Finset I) (e : I → ℕ) (j : I → I)
    (outside : ∀ i ∈ F, j i ∉ F)
    (unique : ∀ i ∈ F, ∀ k ∈ F, p < e i → p < e k → j i = j k → i=k)
    (price : ∀ i ∈ F, e i + e (j i) ≤ 2*p) :
    let S := F ∪ (F.filter fun i => p < e i).image j
    (∑ i ∈ S, e i) ≤ S.card*p := by
  let L := F.filter fun i => p < e i
  have sub : L ⊆ F := filter_subset _ _
  have inj : Set.InjOn j L := by
    intro i hi k hk eq
    exact unique i (sub hi) k (sub hk) (mem_filter.mp hi).2 (mem_filter.mp hk).2 eq
  have dis : Disjoint F (L.image j) := by
    rw [Finset.disjoint_left]
    intro x hx inJ
    obtain ⟨i,hi,rfl⟩ := mem_image.mp inJ
    exact outside i (sub hi) hx
  change (∑ i ∈ F ∪ L.image j, e i) ≤ (F ∪ L.image j).card*p
  rw [sum_union dis,card_union_of_disjoint dis,card_image_of_injOn inj,sum_image inj]
  have pairs := sum_le_sum (s := L) fun i h => price i (sub h)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at pairs
  have cheap (i) (h : i ∈ F \ L) : e i ≤ p := by
    obtain ⟨hi,no⟩ := mem_sdiff.mp h
    exact le_of_not_gt (fun gt => no (mem_filter.mpr ⟨hi,gt⟩))
  have rest := sum_le_sum cheap
  rw [sum_const,smul_eq_mul] at rest
  have eq := congrArg (fun n => n*p) (card_sdiff_add_card_eq_card sub)
  simp only [Nat.add_mul] at eq ⊢
  rw [← sum_sdiff (f := e) sub]
  rw [← Nat.mul_assoc,Nat.mul_right_comm] at pairs
  omega

end Pebbling
#print axioms Pebbling.gateway_charge
#print axioms Pebbling.charged_sum
