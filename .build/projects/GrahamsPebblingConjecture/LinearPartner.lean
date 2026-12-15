import LinearDemands
import TreeYield

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I}

theorem linear_partner_demand (C : Config (V × I)) (c b p goal : ℕ)
    (pos : 1 ≤ c)
    (route : ∀ (k : ℕ) (D : Config V), c*k+b < ∑ x, D x → Produces G D (pile r (k+1)))
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Produces H D (pile t goal))
    (mass : c*(p-1)+b*Fintype.card I < (∑ z, C z)+(c-1)*∑ i, C (r,i)) :
    Produces (G □ H) C (pile (r,t) goal) := by
  have chooseCredit (D : Config V) : ∃ k, Produces G D (pile r k) ∧
      (∑ x, D x)+(c-1)*D r ≤ c*k+b := by
    let R := Function.update D r 0
    have eq : R + pile r (D r) = D := by
      ext x
      by_cases h : x = r <;> simp [R,pile,h]
    have size : (∑ x, R x) + D r = ∑ x, D x := by
      calc
        _ = ∑ x, (R + pile r (D r)) x := by simp [sum_add_distrib,pile]
        _ = _ := by rw [eq]
    let n := ∑ x, R x
    let k := (n+c-1-b)/c
    have mod := Nat.mod_lt (n+c-1-b) pos
    have div : (n+c-1-b)%c+c*k = n+c-1-b := Nat.mod_add_div _ _
    have hit : Produces G R (pile r k) := by
      cases e : k with
      | zero =>
        apply Produces.of_le
        intro x
        simp [pile]
      | succ m =>
        apply route m
        rw [e,Nat.mul_succ] at div
        change c*m+b < n
        omega
    have both := hit.add (Produces.of_le (le_refl (pile r (D r))))
    rw [eq,RootTree.join_pile] at both
    refine ⟨_,both,?_⟩
    rw [Nat.mul_add,Nat.sub_mul,one_mul]
    have paid : n ≤ c*k+b := by omega
    have mono := Nat.mul_le_mul_right (D r) pos
    rw [one_mul] at mono
    change n+D r = _ at size
    omega
  choose q hit budget using fun i => chooseCredit (fun x => C (x,i))
  have bound := sum_le_sum (s := univ) fun i _ => budget i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at bound
  rw [Fintype.sum_prod_type,sum_comm] at mass
  apply independent_fiber_packet_delivery C q goal hit
  apply base
  by_contra! small
  have le := Nat.mul_le_mul_left c (show (∑ i, q i) ≤ p-1 by omega)
  rw [mul_comm (Fintype.card I)] at bound
  omega

theorem linear_partner_graham (c q p : ℕ) (pos : 1 ≤ c)
    (route : ∀ (k : ℕ) (D : Config V), c*k+(q-1) < ∑ x, D x → Produces G D (pile r (k+1)))
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : c*(p-1)+(q-1)*Fintype.card I < q*p)
    (C : Config (V × I)) (size : q*p ≤ ∑ z, C z) :
    Solvable (G □ H) C (r,t) :=
  linear_partner_demand C c (q-1) p 1 pos route base
    (lt_of_lt_of_le ratio (size.trans (Nat.le_add_right _ _)))

end Pebbling
#print axioms Pebbling.linear_partner_demand
#print axioms Pebbling.linear_partner_graham
