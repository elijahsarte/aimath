import TreeOrdinary
namespace Pebbling
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {p : ℕ} {C : Config V}

theorem empty_budget (order : Fintype.card V ≤ p) (big : p < ceilingMass C)
    (Z : Finset V) (zeros : ∀ z ∈ Z, C z = 0) :
    p+2+Z.card ≤ ∑ z,C z := by
  have point (z : V) : 2*((C z+1)/2) + (if z ∈ Z then 1 else 0) ≤ C z+1 := by
    by_cases h : z ∈ Z
    · simp [h,zeros z h]
    simp [h]; omega
  have sum := sum_le_sum (s := univ) fun z _ => point z
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at sum
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,smul_eq_mul,
    Nat.mul_one,Nat.cast_id] at sum
  unfold ceilingMass at big
  omega

theorem short_payment
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (fail : ¬ Produces G C (pile r 2))
    (B : Config V) (le : B ≤ C) (first : Solvable G B r)
    (room : p+(∑ z,B z) ≤ ∑ z,C z) : False := by
  have eq : B+(C-B) = C := by
    ext z
    exact Nat.add_sub_of_le (le z)
  have sum := congrArg (fun D : Config V => ∑ z,D z) eq
  simp only [Pi.add_apply,sum_add_distrib] at sum
  have win := first.add (base (C-B) (by omega))
  rw [eq,RootTree.join_pile] at win
  exact fail win

end Pebbling
#print axioms Pebbling.empty_budget
#print axioms Pebbling.short_payment
