import GatewayCharge
import GatewayOdd

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem lateral_reserve {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (k : ℕ)
    (avail : k ≤ pairMass (fiberAt C i))
    (enough : p ≤ (∑ x, C (x,a)) + k)
    (rich : 2*p+k < layerCost C i + layerCost C j) :
    Solvable (G □ H) C (r,t) := by
  let D := fiberAt C i
  obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun x => D x / 2) k avail
  let R := fun x => D x - 2*Q x
  have cost : ceilingMass R + k = layerCost C i := by
    rw [← size]
    unfold ceilingMass layerCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have h : Q x ≤ D x / 2 := fit x
    change (D x - 2*Q x + 1)/2 + Q x = (D x + 1)/2
    omega
  let B := prismStock R (fiberAt C j)
  have total : ceilingMass B = ceilingMass R + layerCost C j := by
    simp [B,ceilingMass,prismStock,layerCost,fiberAt,Fintype.sum_prod_type,sum_add_distrib,add_comm]
  have hit := edge_prism_double ij.symm
    (odd_clique base two B false (by rw [total,Fintype.card_bool]; omega))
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
#print axioms Pebbling.lateral_reserve
