import ColumnHeights

namespace Pebbling
open Finset

variable {V : Type*} [Fintype V]

/-- Integer Kraft-type witness for every demand simultaneously. -/
theorem column_witness (s : V → ℕ) (k D : ℕ) (sites : Finset V)
    (size : sites.card ≤ k+1) (bound : ∀ v ∈ sites, s v ≤ D)
    (weight : 2^D ≤ ∑ v ∈ sites, (2:ℕ)^(D - s v)) (d : ℕ) :
    heightDemand d ≤ k + ∑ v, heightDemand (d - s v) := by
  have pay (v : V) (hv : v ∈ sites) :
      2^d * 2^(D - s v) ≤ (2:ℕ)^D * (1 + heightDemand (d - s v)) := by
    have pos : 0 < (2:ℕ)^(d - s v) := Nat.pow_pos (by decide)
    unfold heightDemand
    rw [Nat.add_sub_of_le pos, ← pow_add, ← pow_add]
    have := bound v hv
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have total := (Nat.mul_le_mul_left (2^d) weight)
  rw [Finset.mul_sum] at total
  have all := total.trans (sum_le_sum pay)
  rw [← Finset.mul_sum, sum_add_distrib, Nat.mul_comm (2^d)] at all
  have cut := (Nat.mul_le_mul_left_iff (show 0 < (2:ℕ)^D from Nat.pow_pos (by decide))).mp all
  simp only [sum_const] at cut
  change 2^d ≤ sites.card * 1 + _ at cut
  have more := sum_le_sum_of_subset_of_nonneg (subset_univ sites)
    (f := fun v => heightDemand (d - s v)) (fun _ _ _ => Nat.zero_le _)
  unfold heightDemand at *
  omega

end Pebbling
