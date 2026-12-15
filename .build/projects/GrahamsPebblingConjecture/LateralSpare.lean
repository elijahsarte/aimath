import GatewayCharge
import GatewayOdd

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem lateral_spare {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (k : ℕ)
    (avail : k ≤ pairMass (fiberAt C i))
    (enough : p ≤ (∑ x, C (x,a)) + k)
    (rich : 2*p+2*k < (∑ x, C (x,i)) + layerCost C j) (heavy : p < layerCost C j) :
    Solvable (G □ H) C (r,t) := by
  let D := fiberAt C i
  obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun x => D x / 2) k avail
  let R := fun x => D x - 2*Q x
  have mass : (∑ x, R x) + 2*k = ∑ x, C (x,i) := by
    rw [← size,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h : Q x ≤ D x / 2 := fit x
    change D x - 2*Q x + 2*Q x = D x
    omega
  obtain ⟨A,B,sa,sb,supply⟩ := extract_gateway base two (fiberAt C j)
    (layerCost C j - p - 1) 0 ij.symm ij.symm (by
      change p + (layerCost C j - p - 1) + 0 < layerCost C j
      omega)
  have independent := (base (R+(A+B)) (by
    simp only [Pi.add_apply,sum_add_distrib,sa,sb]
    omega)).layer H i
  rw [layer_pile,layer_add,layer_add] at independent
  have first := (Produces.of_le (le_refl (layer i R))).add supply
  rw [add_left_comm] at first
  have hit := first.trans ((Produces.of_le (le_refl (pile (r,i) 1))).add independent)
  rw [RootTree.join_pile] at hit
  have one := hit.trans (Produces.move (w := (r,a)) (boxProd_adj_right.mpr ia))
  have step (x : V) : (G □ H).Adj (x,i) (x,a) := boxProd_adj_right.mpr ia
  have send : Produces (G □ H) (layer i (Q+Q)) (layer a Q) := by
    have out := Produces.sum univ _ _ fun x _ => Produces.pairs (step x) (Q x)
    have src : (∑ x, pile (x,i) (2*Q x)) = layer i (Q+Q) := by
      ext ⟨y,l⟩
      by_cases h : l = i <;> simp [Finset.sum_apply,pile,layer,h,two_mul]
    have dst : (∑ x, pile (x,a) (Q x)) = layer a Q := by
      ext ⟨y,l⟩
      by_cases h : l = a <;> simp [Finset.sum_apply,pile,layer,h]
    rwa [src,dst] at out
  have other := (base (fiberAt C a + Q) (by
    simp only [Pi.add_apply,sum_add_distrib,size]; exact enough)).layer H a
  rw [layer_pile,layer_add] at other
  have second := ((Produces.of_le (le_refl (layer a (fiberAt C a)))).add send).trans other
  have both := one.add second
  rw [RootTree.join_pile] at both
  apply (Produces.of_le _).trans (both.trans (Produces.move (boxProd_adj_right.mpr atgt)))
  intro z
  obtain ⟨x,l⟩ := z
  have h : Q x ≤ C (x,i) / 2 := fit x
  by_cases li : l = i
  · subst l
    simp [layer,ia.ne,ij.ne,R,D,fiberAt]; omega
  by_cases la : l = a
  · subst l; simp [layer,li,aj,fiberAt]
  by_cases lj : l = j
  · subst l; simp [layer,li,la,fiberAt]
  simp [layer,li,la,lj]

end Pebbling
#print axioms Pebbling.lateral_spare
