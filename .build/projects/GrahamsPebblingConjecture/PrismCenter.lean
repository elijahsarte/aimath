import PrismSeed

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {r : V} {p : ℕ}

omit [Fintype I] in
theorem edge_prism_lift {H : SimpleGraph I} {T D : Config V} {i t : I} (hi : H.Adj i t)
    (hit : Solvable (withClique G Bool) (prismStock T D) (r,false)) :
    Solvable (G □ H) (layer t T + layer i D) (r,t) := by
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
theorem shift_to_center {H : SimpleGraph I} (G : SimpleGraph V) (C : Config (V × I)) {i j t : I}
    (hj : H.Adj j t) (ne : i ≠ j) :
    Produces (G □ H) C
      (layer t (fun x => C (x,j) / 2) + layer i (fiberAt C i)) := by
  have edge (x : V) : (G □ H).Adj (x,j) (x,t) :=
    boxProd_adj_right.mpr hj
  have send := Produces.sum univ _ _ (fun x _ => Produces.pairs (edge x) (C (x,j) / 2))
  have available : (∑ x, pile (x,j) (2 * (C (x,j) / 2))) ≤ layer j (fiberAt C j) := by
    intro ⟨y,l⟩
    by_cases h : l = j <;> simp [Finset.sum_apply,pile,layer,fiberAt,h]
    omega
  have out : (∑ x, pile (x,t) (C (x,j) / 2)) = layer t (fun x => C (x,j) / 2) := by
    ext ⟨y,l⟩
    by_cases h : l = t <;> simp [Finset.sum_apply,pile,layer,h]
  rw [out] at send
  exact (Produces.of_le (distinct_supply C ne.symm)).trans
    (((Produces.of_le available).trans send).add (Produces.of_le le_rfl))

theorem prism_seed_center {d : ℕ}
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (seed : ∀ T D : Config V, Fintype.card V + d < ∑ x, (D x + 1) / 2 →
      (2 * (Fintype.card V + d) ≤ (∑ x, T x) + ∑ x, D x ∨ d + 2 ≤ ∑ x, T x) →
      Solvable (withClique G Bool) (prismStock T D) (r,false))
    (C : Config (V × I)) (t : I) {H : SimpleGraph I}
    (center : ∀ i, i ≠ t → H.Adj i t) (size : Fintype.card I * (Fintype.card V + d) ≤ ∑ z, C z) :
    Solvable (G □ H) C (r,t) := by
  let p := Fintype.card V + d
  classical
  by_contra bad
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)) (K : SimpleGraph J), (∀ j, j ≠ s → K.Adj j s) ∧ Fintype.card J = n ∧
      Fintype.card J * p ≤ (∑ z, D z) ∧ ¬ Solvable (G □ K) D (r,s)
  have existsFailure : ∃ n, fails n :=
    ⟨_, I, inferInstance, inferInstance, t, C, H, center, rfl, size, bad⟩
  obtain ⟨J, fintype, decEq, s, D, K, cen, order, mass, failsD⟩ := Nat.find_spec existsFailure
  have expensive (j : J) (ne : j ≠ s) : p < layerCost D j := by
    by_contra! cheap
    let keep : Finset J := univ.erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have cheapOutside (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      have eq : i = j := by simpa [keep] using hi
      rwa [eq]
    obtain ⟨sizeKeep, lift⟩ := retain_bound_on G K keep ⟨s, hs⟩ r p D mass cheapOutside
      (fun i hi => cen i (fun h => hi (h.symm ▸ hs)))
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, retained keep ⟨s, hs⟩ D,
        K.induce (keep : Set J), ?_, cardKeep, ?_, ?_⟩
      · exact fun i h => cen i.val (fun e => h (Subtype.ext e))
      · simpa only [cardKeep] using sizeKeep
      · exact fun h => failsD (lift h)
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  let S := univ.erase s
  have card : S.card + 1 = Fintype.card J := by
    simpa only [S,card_univ] using card_erase_add_one (mem_univ s)
  have total : Fintype.card J * p ≤ (∑ i ∈ S, ∑ x, D (x,i)) + ∑ x, D (x,s) := by
    rw [sum_erase_add univ (fun i => ∑ x, D (x,i)) (mem_univ s)]
    rwa [Fintype.sum_prod_type,sum_comm] at mass
  by_cases non : S.Nonempty
  · obtain ⟨i,hi⟩ := non
    have is := (mem_erase.mp hi).1
    by_cases extra : (S.erase i).Nonempty
    · obtain ⟨j,hj⟩ := extra
      obtain ⟨ji,js⟩ := mem_erase.mp hj
      have jt := (mem_erase.mp js).1
      have hD := expensive j jt
      have large : Fintype.card V + d < ∑ x, fiberAt D j x :=
        hD.trans_le (sum_le_sum fun x _ => by simp only [fiberAt]; omega)
      have empty := expensive_empty base (fiberAt D j) large
        (fun pair => failsD (donor_two_on D r (cen j jt) pair))
      change D (r,j) = 0 at empty
      have ineq (x : V) : (D (x,j) + 1) / 2 + (if x = r then 1 else 0) ≤ D (x,j) / 2 + 1 := by
        split <;> grind
      have count := sum_le_sum (s := univ) (fun x _ => ineq x)
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,smul_eq_mul,mul_one,
        card_univ] at count
      unfold layerCost at hD
      unfold p at hD
      have good := seed (fun x => D (x,j) / 2) (fiberAt D i) (expensive i is)
        (Or.inr (show d + 2 ≤ layerPairs D j by unfold layerPairs; omega))
      exact failsD ((shift_to_center G D (cen j jt) ji.symm).trans (edge_prism_lift (cen i is) good))
    · have eq : S = {i} := by
        have := not_nonempty_iff_eq_empty.mp extra
        rw [← insert_erase hi,this]; simp
      rw [eq,card_singleton] at card
      rw [eq,sum_singleton,← card] at total
      have good := seed (fiberAt D s) (fiberAt D i) (expensive i is)
        (Or.inl (by unfold fiberAt; unfold p at total; omega))
      exact failsD ((Produces.of_le (distinct_supply D is.symm)).trans (edge_prism_lift (cen i is) good))
  · have eq := not_nonempty_iff_eq_empty.mp non
    rw [eq,card_empty] at card
    rw [eq,sum_empty,zero_add,← card,zero_add,one_mul] at total
    have route := (base (fiberAt D s) total).layer K s
    rw [layer_pile] at route
    apply failsD
    apply Produces.trans _ route
    apply Produces.of_le
    intro ⟨x,l⟩
    by_cases h : l = s <;> simp [layer,fiberAt,h]


theorem odd_core_seed_center {d : ℕ}
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (seed : ∀ u : Config V, (∑ x, u x) = Fintype.card V + d + 1 →
      ¬ Produces G (oddCore u) (pile r 2) →
      ∀ T E : Config V, min (d + 2) (2 * (Fintype.card V + d) - ∑ x, oddCore u x) ≤
        (∑ x, T x) + ∑ x, E x →
        Solvable (withClique G Bool) (prismStock T (oddCore u + E)) (r,false))
    (C : Config (V × I)) (t : I) {H : SimpleGraph I}
    (center : ∀ i, i ≠ t → H.Adj i t) (size : Fintype.card I * (Fintype.card V + d) ≤ ∑ z, C z) :
    Solvable (G □ H) C (r,t) := by
  apply prism_seed_center base _ C t center size
  intro T D heavy threshold
  obtain ⟨u,le,total⟩ := subconfig_of_size (fun x => (D x + 1) / 2)
    (Fintype.card V + d + 1) heavy
  have fits : oddCore u ≤ D := by
    intro x
    have h : u x ≤ (D x + 1) / 2 := le x
    simp only [oddCore]
    omega
  by_cases pair : Produces G (oddCore u) (pile r 2)
  · exact donor_two (prismStock T D) r (show true ≠ false by decide)
      ((Produces.of_le fits).trans pair)
  let E := D - oddCore u
  have eq : oddCore u + E = D := by
    ext x
    have h : oddCore u x ≤ D x := fits x
    simp only [E,Pi.add_apply,Pi.sub_apply]
    omega
  have h := congrArg (fun A : Config V => ∑ x, A x) eq
  simp only [Pi.add_apply,sum_add_distrib] at h
  have finish := seed u total pair T E (by omega)
  rwa [eq] at finish

end Pebbling
#print axioms Pebbling.odd_core_seed_center
