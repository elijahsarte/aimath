import TwoIncidence
namespace Pebbling.OddFailure
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)} {X : Finset I} (h : OddFailure G r p H t C X)
include h

theorem other_single {u v : I} (uv : u ≠ v)
    (many : 3 ≤ (X.filter fun i => p < layerCost C i ∧ u ∈ gateways H t i).card) :
    (X.filter fun i => p < layerCost C i ∧ v ∈ gateways H t i).card ≤ 1 := by
  let S := X.filter fun i => p < layerCost C i ∧ u ∈ gateways H t i
  let T := X.filter fun i => p < layerCost C i ∧ v ∈ gateways H t i
  have one : (S ∩ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,b⟩ := mem_inter.mp hi
    obtain ⟨c,d⟩ := mem_inter.mp hj
    obtain ⟨ix,ci,iu⟩ := mem_filter.mp a
    obtain ⟨jx,cj,ju⟩ := mem_filter.mp c
    obtain ⟨iu,ut⟩ := (mem_gateways u).mp iu
    obtain ⟨iv,vt⟩ := (mem_gateways v).mp (mem_filter.mp b).2.2
    exact h.overlap ix jx ci cj uv ut vt iu iv ((mem_gateways u).mp ju).1
      ((mem_gateways v).mp (mem_filter.mp d).2.2).1
  have large : 1 < (S \ T).card := by
    have := card_sdiff_add_card_inter S T
    change 3 ≤ S.card at many
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp large
  obtain ⟨si,ti⟩ := mem_sdiff.mp hi
  obtain ⟨sj,tj⟩ := mem_sdiff.mp hj
  obtain ⟨_,ci,iu⟩ := mem_filter.mp si
  obtain ⟨_,cj,ju⟩ := mem_filter.mp sj
  obtain ⟨iu,ut⟩ := (mem_gateways u).mp iu
  have pay := pair_payment h.two ne iu ((mem_gateways u).mp ju).1 ut ci cj
  change T.card ≤ 1
  by_contra! two
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  have dis : Disjoint ({i,j} : Finset I) {a,b} := by
    apply Finset.disjoint_left.mpr
    intro k hk hw
    have kt : k ∈ T := (insert_subset ha (singleton_subset_iff.mpr hb)) hw
    rcases mem_insert.mp hk with e|e
    · exact ti (e ▸ kt)
    exact tj (mem_singleton.mp e ▸ kt)
  obtain ⟨_,ca,av⟩ := mem_filter.mp ha
  obtain ⟨_,cb,bv⟩ := mem_filter.mp hb
  obtain ⟨av,vt⟩ := (mem_gateways v).mp av
  exact h.bad (two_payments dis pay (pair_payment h.two ab av
    ((mem_gateways v).mp bv).1 vt ca cb))

theorem impossible : False := by
  have many (i) (hi : i ∈ X) (ci : p < layerCost C i) : 2 ≤ (gateways H t i).card := by
    obtain ⟨a,b,ne,ta,tb,ai,bi⟩ := h.ways i (h.distinct hi) (h.far ci)
    exact one_lt_card.mpr ⟨a,(mem_gateways a).mpr ⟨ai.symm,ta.symm⟩,
      b,(mem_gateways b).mpr ⟨bi.symm,tb.symm⟩,ne⟩
  have inside (i) : gateways H t i ⊆ X := fun u hu => h.near u ((mem_gateways u).mp hu).2
  have bound : (∑ i ∈ X,layerCost C i) ≤ X.card*p := by
    by_cases small : ∀ u ∈ X, (X.filter fun i => p < layerCost C i ∧ u ∈ gateways H t i).card ≤ 2
    · exact incidence_bound 2 (by decide) X _ (gateways H t) many
        (fun i _ _ => inside i) (fun _ hi ci _ hu => h.price hi ci hu) small
    push Not at small
    obtain ⟨u,_,large⟩ := small
    apply incidence_bound 1 (by decide) X _ (fun i => (gateways H t i).erase u)
    · intro i hi ci
      have := many i hi ci
      by_cases m : u ∈ gateways H t i
      · have := card_erase_add_one m; omega
      rw [erase_eq_of_notMem m]
      omega
    · exact fun i _ _ v hv => inside i (mem_erase.mp hv).2
    · exact fun _ hi ci _ hv => h.price hi ci (mem_erase.mp hv).2
    intro v _
    by_cases e : v = u
    · subst v; simp
    apply le_trans _ (h.other_single (Ne.symm e) large)
    apply card_le_card
    intro i hi
    obtain ⟨hx,ci,vi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hx,ci,(mem_erase.mp vi).2⟩
  have rich := h.rich
  have := h.target
  rw [add_mul,one_mul] at rich
  omega

end Pebbling.OddFailure
namespace Pebbling
open SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

theorem two_ways_odd (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ways : TwoWays H t) (C : Config (V × I)) (high : Fintype.card I*p < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  by_contra bad
  obtain ⟨_,h⟩ := odd_reduce base two ways high bad
  exact h.impossible
end Pebbling
#print axioms Pebbling.OddFailure.impossible
#print axioms Pebbling.two_ways_odd
