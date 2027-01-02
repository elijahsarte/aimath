import GatewayCharge
import TreeYield
import RowFrame

namespace Pebbling.OddArm
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t i a : I} {p : ℕ}

def branch (a i : I) (A X : Config V) := layer a A + layer i X

theorem finish
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (A X : Config V)
    (big : 2*p < ceilingMass X+ceilingMass A) :
    Solvable (G □ H) (branch a i A X) (r,t) := by
  have total : ceilingMass (prismStock A X) = ceilingMass X + ceilingMass A := by
    simp [ceilingMass,prismStock,Fintype.sum_prod_type,sum_add_distrib,add_comm]
  have pair := odd_clique base two (prismStock A X) false (by rw [total,Fintype.card_bool]; exact big)
  exact (edge_prism_double ia pair).trans (Produces.move (boxProd_adj_right.mpr atgt))

theorem shift {j : I} (edge : H.Adj i j) (X Q : Config V)
    (fit : ∀ z, Q z ≤ X z/2) :
    ∃ R : Config V, Produces (G □ H) (layer i X) (layer i R+layer j Q) ∧
      ceilingMass R+(∑ z, Q z) = ceilingMass X := by
  let R : Config V := fun z => X z-2*Q z
  have split : R+(Q+Q) = X := by
    ext z
    have := fit z
    simp only [R,Pi.add_apply]
    omega
  have send : Produces (G □ H) (layer i (Q+Q)) (layer j Q) := by
    have step (x : V) : (G □ H).Adj (x,i) (x,j) := boxProd_adj_right.mpr edge
    have out := Produces.sum univ _ _ fun x _ => Produces.pairs (step x) (Q x)
    have src : (∑ x, pile (x,i) (2*Q x)) = layer i (Q+Q) := by
      ext ⟨y,l⟩
      by_cases h : l = i <;> simp [Finset.sum_apply,pile,layer,h,two_mul]
    have dst : (∑ x, pile (x,j) (Q x)) = layer j Q := by
      ext ⟨y,l⟩
      by_cases h : l = j <;> simp [Finset.sum_apply,pile,layer,h]
    rwa [src,dst] at out
  have step := (Produces.of_le (le_refl (layer i R))).add send
  rw [← layer_add,split] at step
  refine ⟨R,step,?_⟩
  unfold ceilingMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have := fit z
  unfold R
  omega

theorem feed
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (A X : Config V) (k : ℕ)
    (big : 2*p+2*k < ceilingMass X+ceilingMass A) :
    ∃ W : Config V, (∑ z, W z) = k ∧
      Produces (G □ H) (branch a i A X) (pile (r,t) 1+layer t W) := by
  let pool := fun z => (A z+X z/2)/2
  have cap : k ≤ ∑ z, pool z := by
    have h := sum_le_sum (s := univ) (f := fun z => (X z+1)/2+(A z+1)/2)
      (g := fun z => 2*pool z+2) (fun z _ => by unfold pool; omega)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at h
    have := order_le_rooted_sufficient r base
    unfold ceilingMass at big
    omega
  obtain ⟨W,le,count⟩ := subconfig_of_size pool k cap
  let Q := fun z => 2*W z-A z
  have fit (z) : Q z ≤ X z/2 := by
    have h : W z ≤ (A z+X z/2)/2 := le z
    unfold Q
    omega
  obtain ⟨R,step,cost⟩ := shift (G := G) ia X Q fit
  obtain ⟨S,give,expense⟩ := shift (G := G) atgt (A+Q) W (by
    intro z
    simp only [Pi.add_apply,Q]
    omega)
  have loss : (∑ z, Q z)+ceilingMass A ≤ k+ceilingMass (A+Q) := by
    rw [← count]
    unfold ceilingMass
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    simp only [Pi.add_apply,Q]
    omega
  have hit := finish base two ia atgt S R (by omega)
  refine ⟨W,count,?_⟩
  have move := (Produces.of_le (le_refl (layer a A))).add step
  rw [add_comm (layer i R),← add_assoc,← layer_add] at move
  have next := give.add (Produces.of_le (le_refl (layer i R)))
  rw [add_right_comm] at next
  exact move.trans (next.trans (hit.add (Produces.of_le le_rfl)))

end Pebbling.OddArm
#print axioms Pebbling.OddArm.feed
