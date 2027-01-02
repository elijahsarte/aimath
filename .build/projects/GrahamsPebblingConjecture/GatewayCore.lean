import CenterDonors

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I} {C : Config (V × I)} {r : V} {d : ℕ}

theorem gateway_core
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (seed : TwoSeed G r d)
    (t : I) (S : Finset I) (near : ∀ s ∈ S, H.Adj s t)
    (cover : ∀ i, i ≠ t → i ∉ S → ∃ s ∈ S, H.Adj i s)
    (extra : ℕ)
    (small : ∀ K : Finset I, S ⊆ K → ∀ ht : t ∈ K, K.card ≤ 4 * S.card + 1 →
      ∀ D : Config (V × K), K.card * (Fintype.card V + d) + extra ≤ ∑ z, D z →
        Solvable (G □ H.induce (K : Set I)) D (r,⟨t,ht⟩))
    (large : Fintype.card I * (Fintype.card V + d) + extra ≤ ∑ z, C z) :
    Solvable (G □ H) C (r,t) := by
  classical
  by_contra bad
  let p := Fintype.card V + d
  let E := fun s => univ.filter (fun i => H.Adj i s ∧ p < layerCost C i)
  have limit (s : I) (hs : s ∈ S) : (E s).card ≤ 3 := by
    by_contra! many
    exact bad (four_donors_solve base seed (near s hs) (E s) many
      (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2))
  let K := insert t (S ∪ S.biUnion E)
  have ht : t ∈ K := mem_insert_self ..
  have inc : S ⊆ K := fun i hi => mem_insert_of_mem (mem_union_left _ hi)
  have bound : K.card ≤ 4 * S.card + 1 := by
    have sum := sum_le_sum limit
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at sum
    have ub := card_biUnion_le (s := S) (t := E)
    have add := card_union_le S (S.biUnion E)
    have ins := card_insert_le t (S ∪ S.biUnion E)
    unfold K
    omega
  have send (i : I) : ∃ s : K, i ∉ K → H.Adj i s.val ∧ layerCost C i ≤ p := by
    by_cases h : i ∈ K
    · exact ⟨⟨t,ht⟩,fun no => (no h).elim⟩
    obtain ⟨s,hs,edge⟩ := cover i (fun e => h (e.symm ▸ ht)) (fun hi => h (inc hi))
    refine ⟨⟨s,inc hs⟩,fun _ => ⟨edge,?_⟩⟩
    by_contra! expensive
    apply h
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨s,hs,mem_filter.mpr ⟨mem_univ _,edge,expensive⟩⟩))
  choose gateway hg using send
  have mass : K.card * p + extra + Kᶜ.card * p ≤ ∑ z, C z := by
    have eq := congrArg (· * p) (card_compl_add_card K)
    rw [Nat.add_mul] at eq
    change Fintype.card I * p + extra ≤ _ at large
    omega
  have loss := omitted_layer_cost_of_unsolved G H K gateway r ⟨t,ht⟩ C
    _ _ mass (fun i hi => (hg i hi).1) (small K inc ht bound) bad
  have cap := sum_le_sum (s := Kᶜ) (fun i hi => (hg i (mem_compl.mp hi)).2)
  rw [sum_const,smul_eq_mul] at cap
  omega

end Pebbling
#print axioms Pebbling.gateway_core
