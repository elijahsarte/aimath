import LateralSingle
import TreeOrdinary

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem quad_order_transfer {i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ij : H.Adj i j) (jb : H.Adj j b) (bt : H.Adj b t) (ib : i ≠ b)
    (C : Config (V × I)) (q k : ℕ)
    (need : p < layerCost C i + q)
    (stock : Fintype.card V+2*q ≤ pairMass (fiberAt C j))
    (small : k+2*q ≤ pairMass (fiberAt C j))
    (enough : p ≤ (∑ x, C (x,b)) + k)
    (rich : p+2*k+4*q ≤ ∑ x, C (x,j)) :
    Solvable (G □ H) C (r,t) := by
  let D := fiberAt C i
  let J := fiberAt C j
  have capacity : q ≤ ∑ x, J x / 4 := by
    have h := sum_le_sum (s := univ) (f := fun x => J x / 2)
      (g := fun x => 2*(J x / 4)+1) (fun x _ => by omega)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at h
    change Fintype.card V+2*q ≤ ∑ x, J x / 2 at stock
    omega
  obtain ⟨W,le,count⟩ := subconfig_of_size (fun x => J x / 4) q capacity
  let Q := fun x => 2*W x
  have fit (x) : Q x ≤ J x / 2 := by
    have h : W x ≤ J x / 4 := le x
    unfold Q
    omega
  let R := fun x => J x - 2*Q x
  let B := layer i (D+Q) + layer j R + layer b (fiberAt C b)
  have bi : fiberAt B i = D+Q := by ext x; simp [fiberAt,B,layer,ij.ne,ib,D]
  have bj : fiberAt B j = R := by ext x; simp [fiberAt,B,layer,ij.ne.symm,jb.ne]
  have bb (x) : B (x,b) = C (x,b) := by simp [B,layer,ib.symm,jb.ne.symm,fiberAt]
  have cost : ceilingMass (D+Q) = layerCost C i + q := by
    rw [← count]
    unfold ceilingMass layerCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    change (D x + 2*W x + 1)/2 = (D x + 1)/2 + W x
    omega
  have mass : (∑ x, R x) + 4*q = ∑ x, C (x,j) := by
    rw [← count,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h : W x ≤ J x / 4 := le x
    change J x - 2*(2*W x) + 4*W x = J x
    omega
  have pairs : pairMass R + 2*q = pairMass (fiberAt C j) := by
    rw [← count,mul_sum]
    unfold pairMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h : W x ≤ J x / 4 := le x
    change (J x - 2*(2*W x))/2 + 2*W x = J x / 2
    omega
  have route : Solvable (G □ H) B (r,t) := by
    apply lateral_single base two jb bt ij.symm ib.symm B k
    · rw [bj]; omega
    · simpa only [bb] using enough
    · change p+2*k ≤ ∑ x, fiberAt B j x
      rw [bj]; omega
    change p < ceilingMass (fiberAt B i)
    rwa [bi,cost]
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
    (Produces.of_le (le_refl (layer j R)))).add (Produces.of_le (le_refl (layer b (fiberAt C b))))
  rw [← layer_add] at move
  apply (Produces.of_le _).trans (move.trans route)
  rintro ⟨x,l⟩
  have h : Q x ≤ C (x,j)/2 := fit x
  by_cases li : l = i
  · subst l; simp [layer,ib,ij.ne,D,fiberAt]
  by_cases la : l = b
  · subst l; simp [layer,li,jb.ne.symm,fiberAt]
  by_cases lj : l = j
  · subst l; simp [layer,li,la,R,J,fiberAt]; omega
  simp [layer,li,la,lj]

end Pebbling
#print axioms Pebbling.quad_order_transfer
