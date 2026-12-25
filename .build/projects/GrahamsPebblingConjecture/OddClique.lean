import PrismDemand

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {r : V} {p : ℕ}

theorem odd_clique (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (t : I)
    (size : Fintype.card I * p < ceilingMass C) :
    Produces (withClique G I) C (pile (r,t) 2) := by
  have order := order_le_rooted_sufficient r base
  have total : ceilingMass C = ∑ i, ceilingMass (fiberAt C i) := by
    unfold ceilingMass
    rw [Fintype.sum_prod_type,sum_comm]
  have ex : ∃ i, p < ceilingMass (fiberAt C i) := by
    by_contra! h
    have b := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_const,card_univ,smul_eq_mul,← total] at b
    omega
  obtain ⟨i,large⟩ := ex
  let D := fiberAt C i
  have fit : layer i D ≤ C := by
    intro ⟨x,j⟩
    by_cases e : j = i <;> simp [D,layer,fiberAt,e]
  by_cases e : i = t
  · subst t
    have hit := (two D large).layer (⊤ : SimpleGraph I) i
    rw [layer_pile] at hit
    exact (Produces.of_le fit).trans hit
  have le : ceilingMass D - (p+1) ≤ pairMass D := by
    have := expensive_pair_mass D
    omega
  obtain ⟨Q,ok,sq⟩ := subconfig_of_size (fun x => D x / 2) _ le
  let R := fun x => D x - 2*Q x
  let A := C - layer i R
  have split : A + layer i R = C := by
    ext z
    have hr : layer i R z ≤ layer i D z := by
      simp only [layer,R]
      split <;> omega
    exact Nat.sub_add_cancel (hr.trans (fit z))
  have cost : ceilingMass R + (∑ x, Q x) = ceilingMass D := by
    unfold ceilingMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have o : Q x ≤ D x / 2 := ok x
    unfold R
    omega
  change p < ceilingMass D at large
  have keep := (two R (by omega)).layer (⊤ : SimpleGraph I) i
  rw [layer_pile] at keep
  have edge : (withClique G I).Adj (r,i) (r,t) :=
    boxProd_adj_right.mpr ((top_adj i t).mpr e)
  have last := keep.trans (Produces.pairs edge 1)
  let extra := fun j => if j = i then 1 else 0
  have upper (j : I) : ceilingMass (fiberAt C j) + (if j = t then p else 0) ≤
      (∑ x, sent A t (x,j)) + p + extra j := by
    by_cases ji : j = i
    · subst j
      have eq : (∑ x, sent A t (x,i)) = ∑ x, Q x := by
        apply sum_congr rfl
        intro x _
        have o : Q x ≤ D x / 2 := ok x
        change Q x ≤ C (x,i) / 2 at o
        simp [A,sent,e,layer,R,D,fiberAt]
        omega
      rw [eq]
      change ceilingMass D + _ ≤ _
      simp [extra,e]
      omega
    by_cases jt : j = t
    · subst j
      have h := sum_le_sum (s := univ) (f := fun x => (C (x,t)+1)/2)
        (g := fun x => sent A t (x,t)) (fun x _ => by
          simp [sent,A,layer,ji]; omega)
      simpa [extra,ji,ceilingMass,fiberAt] using h
    have eq : (∑ x, sent A t (x,j)) = pairMass (fiberAt C j) := by
      simp [sent,A,layer,ji,jt,pairMass,fiberAt]
    rw [eq]
    have bound := expensive_pair_mass (fiberAt C j)
    simp [extra,ji,jt]
    omega
  have bound := sum_le_sum (s := univ) fun j _ => upper j
  simp only [sum_add_distrib,← total,sum_const,card_univ,smul_eq_mul] at bound
  have eq : (∑ j, ∑ x, sent A t (x,j)) = ∑ x, compressed A t x := sum_comm
  rw [eq] at bound
  simp [extra] at bound
  have route := (base (compressed A t) (by omega)).layer (⊤ : SimpleGraph I) t
  rw [layer_pile] at route
  have both := ((compress_legal G A t).trans route).add last
  have join : pile (r,t) 1 + pile (r,t) 1 = pile (r,t) 2 := by
    ext z
    by_cases h : z = (r,t) <;> simp [pile,h]
  rw [split,join] at both
  exact both

theorem odd_clique_bound (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (t : I)
    (size : Fintype.card I * p ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r,t) := by
  have order := order_le_rooted_sufficient r base
  let d := p - Fintype.card V
  have eq : Fintype.card V + d = p := by unfold d; omega
  rw [← eq] at size
  apply odd_core_seed_clique (d := d) _ _ C t size
  · rwa [eq]
  intro u total bad
  apply False.elim
  apply bad
  apply two
  have cost : ceilingMass (oddCore u) = ∑ x, u x := by
    unfold ceilingMass
    exact sum_congr rfl fun x _ => by unfold oddCore; omega
  omega

end Pebbling
#print axioms Pebbling.odd_clique
#print axioms Pebbling.odd_clique_bound
