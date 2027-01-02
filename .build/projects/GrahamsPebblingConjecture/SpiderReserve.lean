import PrismDemand

namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : V}

omit [DecidableEq V] in
theorem column_rounding (C : Config V) (S : Finset V)
    (loc : ∀ x, 2 ≤ C x → x ∈ S) (L : ℕ) (pos : 0 < L) :
    pairMass C ≤ L * (∑ x, C x / 2 / L) + S.card * (L-1) := by
  have eq : pairMass C = ∑ x ∈ S, C x / 2 := by
    apply (sum_subset (subset_univ S) ?_).symm
    intro x _ hx
    have := mt (loc x) hx
    omega
  have le := sum_le_sum (s := S) (f := fun x => C x / 2)
    (g := fun x => L * (C x / 2 / L) + (L-1)) (fun x _ => by
      have := Nat.mod_add_div (C x / 2) L
      have := Nat.mod_lt (C x / 2) pos
      omega)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← eq] at le
  exact le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L
    (sum_le_sum_of_subset (subset_univ S))) _)

theorem spider_reserve {p : ℕ} {S : Finset V}
    (order : 8 ≤ p ∧ p ≤ 9) (few : S.card ≤ 2)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (profile : ∀ D : Config V, p < ceilingMass D → ¬ across G r D 1 →
      ceilingMass D = p+1 ∧ 4 ≤ pairMass D ∧ ∀ x, 2 ≤ D x → x ∈ S)
    (k : ℕ) (C : Config V) (large : (k+1)*p < ceilingMass C)
    (fail : ¬ across G r C (k+1)) :
    2*((k+1)*p) ≤ (∑ x, C x) + 4 ∧ 4 ≤ ∑ x, C x / 2 / (k+1) := by
  obtain ⟨cost,lower,loc⟩ := across_exception base profile k C large fail
  constructor
  · have eq : ceilingMass C + pairMass C = ∑ x, C x := by
      unfold ceilingMass pairMass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by omega
    rw [Nat.succ_mul] at cost ⊢
    omega
  · by_contra! small
    have le := column_rounding C S loc (k+1) (by omega)
    have h := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt_succ small)
    have h' := Nat.mul_le_mul_right k few
    have h'' := Nat.mul_le_mul_left k order.1
    simp only [Nat.add_sub_cancel] at le
    omega

end Pebbling
#print axioms Pebbling.spider_reserve
