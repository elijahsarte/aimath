import GatewayProduct
import TreeYield

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {p : ℕ}

theorem extract_gateway (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (D : Config V) (a b : ℕ) {i u v : I} (eu : H.Adj i u) (ev : H.Adj i v)
    (stock : p+a+b < ceilingMass D) :
    ∃ A B : Config V, (∑ x, A x) = a ∧ (∑ x, B x) = b ∧
      Produces (G □ H) (layer i D)
        (pile (r,u) 1 + (layer u A + layer v B)) := by
  have h := expensive_pair_mass D
  have ord := order_le_rooted_sufficient r base
  obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun x => D x / 2) (a+b)
    (by change a+b ≤ pairMass D; omega)
  obtain ⟨A,le,count⟩ := subconfig_of_size Q a (by omega)
  let B := Q-A
  have eq : A+B=Q := by ext x; exact Nat.add_sub_of_le (le x)
  have sizeB : (∑ x, B x) = b := by
    rw [← eq] at size
    simp only [Pi.add_apply,sum_add_distrib,count] at size
    omega
  let R := fun x => D x - 2*Q x
  have cost : ceilingMass R + (∑ x, Q x) = ceilingMass D := by
    unfold ceilingMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have hi : Q x ≤ D x / 2 := fit x
    unfold R
    omega
  have route := (two R (by omega)).layer H i
  rw [layer_pile] at route
  have hit := route.trans (Produces.move (w := (r,u)) (boxProd_adj_right.mpr eu))
  have send (Y : Config V) (j : I) (e : H.Adj i j) :
      Produces (G □ H) (layer i (Y+Y)) (layer j Y) := by
    have step (x : V) : (G □ H).Adj (x,i) (x,j) := boxProd_adj_right.mpr e
    have out := Produces.sum univ _ _ fun x _ => Produces.pairs (step x) (Y x)
    have src : (∑ x, pile (x,i) (2*Y x)) = layer i (Y+Y) := by
      ext ⟨y,k⟩
      by_cases h : k = i <;> simp [Finset.sum_apply,pile,layer,h,two_mul]
    have dst : (∑ x, pile (x,j) (Y x)) = layer j Y := by
      ext ⟨y,k⟩
      by_cases h : k = j <;> simp [Finset.sum_apply,pile,layer,h]
    rwa [src,dst] at out
  have full : R+(A+A+(B+B)) = D := by
    ext x
    have hi : Q x ≤ D x / 2 := fit x
    have add : A x + B x = Q x := congrFun eq x
    simp only [Pi.add_apply,R]
    omega
  have both := hit.add ((send A u eu).add (send B v ev))
  rw [← layer_add,← layer_add,full] at both
  exact ⟨A,B,count,sizeB,both⟩

theorem complete_gateway (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (D A : Config V) {u t : I} (edge : H.Adj u t)
    (large : p ≤ ceilingMass D + ∑ x, A x) :
    Solvable (G □ H) (pile (r,u) 1 + (layer u D + layer u A)) (r,t) := by
  have le : ceilingMass D ≤ ∑ x, D x := sum_le_sum fun x _ => by omega
  have hit := (base (D+A) (by simp only [Pi.add_apply,sum_add_distrib]; omega)).layer H u
  rw [layer_pile,layer_add] at hit
  have both := (Produces.of_le (le_refl (pile (r,u) 1))).add hit
  rw [RootTree.join_pile] at both
  exact both.trans (Produces.move (boxProd_adj_right.mpr edge))

end Pebbling
#print axioms Pebbling.extract_gateway
#print axioms Pebbling.complete_gateway
