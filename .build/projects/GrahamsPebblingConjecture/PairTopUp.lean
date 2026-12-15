import LateralReserve
import TreeOrdinary

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem pair_top_up (D J : Config V) (k : ℕ) (low : pairMass D ≤ k)
    (big : 2*k + Fintype.card V ≤ (∑ x, D x) + pairMass J) :
    ∃ Q : Config V, (∀ x, Q x ≤ J x / 2) ∧ pairMass (D+Q) = k := by
  let cap := fun x => (D x + J x / 2) / 2 - D x / 2
  have bound := sum_le_sum (s := univ) (f := fun x => D x + J x / 2)
    (g := fun x => 2*(cap x + D x / 2) + 1) (fun x _ => by unfold cap; omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at bound
  unfold pairMass at low big
  obtain ⟨W,fit,size⟩ := subconfig_of_size cap (k - ∑ x, D x / 2) (by omega)
  let Q := fun x => 2*W x - D x % 2
  refine ⟨Q,?_,?_⟩
  · intro x
    have h := fit x
    change W x ≤ (D x + J x / 2) / 2 - D x / 2 at h
    have hh : W x + D x / 2 ≤ (D x + J x / 2) / 2 := by omega
    unfold Q
    omega
  have eq : pairMass (D+Q) = ∑ x, (D x / 2 + W x) := by
    apply sum_congr rfl
    intro x _
    simp only [Pi.add_apply,Q]
    omega
  rw [eq,sum_add_distrib,size]
  omega

theorem lateral_top_up {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (k : ℕ)
    (low : pairMass (fiberAt C i) ≤ k)
    (big : 2*k + Fintype.card V ≤ (∑ x, C (x,i)) + pairMass (fiberAt C j))
    (enough : p ≤ (∑ x, C (x,a)) + k)
    (rich : 2*p+2*k < (∑ x, C (x,i)) + layerCost C j) :
    Solvable (G □ H) C (r,t) := by
  let D := fiberAt C i
  let J := fiberAt C j
  obtain ⟨Q,fit,size⟩ := pair_top_up D J k low big
  let R := fun x => J x - 2*Q x
  let B := layer i (D+Q) + layer j R + layer a (fiberAt C a)
  have bi : fiberAt B i = D+Q := by ext x; simp [fiberAt,B,layer,ij.ne,ia.ne,D]
  have bj : fiberAt B j = R := by ext x; simp [fiberAt,B,layer,ij.ne.symm,aj.symm]
  have ba (x) : B (x,a) = C (x,a) := by simp [B,layer,aj,ia.ne.symm,fiberAt]
  have pay : ceilingMass R + (∑ x, Q x) = layerCost C j := by
    unfold ceilingMass layerCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h := fit x
    change (J x - 2*Q x + 1)/2 + Q x = (J x + 1)/2
    omega
  have route : Solvable (G □ H) B (r,t) := by
    apply lateral_reserve base two ia atgt ij aj B k
    · rw [bi,size]
    · simpa only [ba] using enough
    change 2*p+k < ceilingMass (fiberAt B i) + ceilingMass (fiberAt B j)
    rw [bi,bj]
    have h := RootTree.mass_decompose (D+Q)
    simp only [Pi.add_apply,sum_add_distrib,size] at h
    change 2*p+2*k < (∑ x, D x) + layerCost C j at rich
    omega
  have step (x : V) : (G □ H).Adj (x,j) (x,i) := boxProd_adj_right.mpr ij.symm
  have send : Produces (G □ H) (layer j (Q+Q)) (layer i Q) := by
    have out := Produces.sum univ _ _ fun x _ => Produces.pairs (step x) (Q x)
    have src : (∑ x, pile (x,j) (2*Q x)) = layer j (Q+Q) := by
      ext ⟨y,l⟩
      by_cases h : l = j <;> simp [Finset.sum_apply,pile,layer,h,two_mul]
    have dst : (∑ x, pile (x,i) (Q x)) = layer i Q := by
      ext ⟨y,l⟩
      by_cases h : l = i <;> simp [Finset.sum_apply,pile,layer,h]
    rwa [src,dst] at out
  have move := (((Produces.of_le (le_refl (layer i D))).add send).add
    (Produces.of_le (le_refl (layer j R)))).add (Produces.of_le (le_refl (layer a (fiberAt C a))))
  rw [← layer_add] at move
  apply (Produces.of_le _).trans (move.trans route)
  rintro ⟨x,l⟩
  have h : Q x ≤ C (x,j)/2 := fit x
  by_cases li : l = i
  · subst l; simp [layer,ia.ne,ij.ne,D,fiberAt]
  by_cases la : l = a
  · subst l; simp [layer,li,aj,fiberAt]
  by_cases lj : l = j
  · subst l; simp [layer,li,la,R,J,fiberAt]; omega
  simp [layer,li,la,lj]

end Pebbling
#print axioms Pebbling.pair_top_up
#print axioms Pebbling.lateral_top_up
