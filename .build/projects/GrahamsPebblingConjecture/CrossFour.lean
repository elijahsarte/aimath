import CrossCredit
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem sum_capped_four (s : Finset I) (c : I → ℕ) (n : ℕ) :
    min n (4 * ∑ i ∈ s, c i) ≤ ∑ i ∈ s, min n (4*c i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,Nat.mul_add]
    omega

theorem cross_credit_four {G : SimpleGraph V} {H : SimpleGraph I}
    {n p : ℕ} (large : 8 ≤ n)
    (route : ∀ r (D : Config V), ∃ k, Produces G D (pile r k) ∧
      (∑ x,D x) ≤ max (n-1+4*k) (7+8*k))
    (base : Sufficient H p)
    (ratio : 7*(Fintype.card I-1) ≤
      (n-8)*(p-Fintype.card I)+min (n-8) (4*(p-1)))
    (order : Fintype.card I ≤ p) :
    Sufficient (G □ H) (n*p) := by
  intro C mass ⟨r,t⟩
  choose c deliver bound using fun i => route r (fun x => C (x,i))
  apply independent_fiber_delivery C c deliver
  apply base
  by_contra! fail
  have total := sum_le_sum (s := univ)
    (f := fun i => (∑ x,C (x,i))+min (n-8) (4*c i))
    (g := fun i => n-1+8*c i) (fun i _ => by have := bound i; omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum] at total
  rw [Fintype.sum_prod_type,sum_comm] at mass
  have agg := sum_capped_four univ c (n-8)
  have one : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  have eq : (n-8)*(p-Fintype.card I)+8*p+n*Fintype.card I =
      n*p+8*Fintype.card I := by
    rw [Nat.mul_sub,Nat.sub_mul,Nat.sub_mul]
    have h := Nat.mul_le_mul_right p large
    have j := Nat.mul_le_mul_right (Fintype.card I) large
    have u := Nat.mul_le_mul_left n order
    have l := Nat.mul_le_mul_left (n-8) order
    rw [Nat.sub_mul,Nat.sub_mul] at l
    omega
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (Fintype.card I) n] at total
  have := Nat.mul_le_mul_right (Fintype.card I) large
  omega
end Pebbling
#print axioms Pebbling.cross_credit_four
