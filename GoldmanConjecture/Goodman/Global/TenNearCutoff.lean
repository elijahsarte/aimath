module

public import Goodman.Global.TenNearUniform

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Maximal exceptional input index for each tenth-factor row. Zero means
all input weights are dominated. -/
def tenBadInput (p i : ℕ) : ℕ :=
  match p, i with
  | 7, 1 => 6
  | 7, 2 => 3
  | 7, 3 => 2
  | 7, 4 => 1
  | 8, 1 => 6
  | 8, 2 => 2
  | 8, 3 => 1
  | 9, 1 => 5
  | 9, 2 => 2
  | 10, 1 => 4
  | 10, 2 => 1
  | 11, 1 => 3
  | 12, 1 => 2
  | 13, 1 => 1
  | _, _ => 0

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_7 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 7)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 7 i < k) :
    tenPairWeight ((7 : ℝ)+1-k) i ≤ D 7 k (7+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_8 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 8)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 8 i < k) :
    tenPairWeight ((8 : ℝ)+1-k) i ≤ D 8 k (8+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_9 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 9)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 9 i < k) :
    tenPairWeight ((9 : ℝ)+1-k) i ≤ D 9 k (9+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_10 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 10)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 10 i < k) :
    tenPairWeight ((10 : ℝ)+1-k) i ≤ D 10 k (10+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_11 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 11)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 11 i < k) :
    tenPairWeight ((11 : ℝ)+1-k) i ≤ D 11 k (11+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_12 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 12)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 12 i < k) :
    tenPairWeight ((12 : ℝ)+1-k) i ≤ D 12 k (12+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem ten_weight_above_cutoff_13 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 13)
    (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput 13 i < k) :
    tenPairWeight ((13 : ℝ)+1-k) i ≤ D 13 k (13+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [tenBadInput] at hgood <;>
    norm_num [tenPairWeight,D,Nat.factorial]

theorem ten_weight_above_cutoff (p k i : ℕ) (hp : 7 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 10) (hgood : tenBadInput p i < k) :
    tenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases hlarge : 14 ≤ p
  · exact ten_pair_weight_rows_uniform p k i hlarge hk hkp hi hi'
  have hp' : p ≤ 13 := by omega
  interval_cases p
  · exact ten_weight_above_cutoff_7 k i hk hkp hi hi' hgood
  · exact ten_weight_above_cutoff_8 k i hk hkp hi hi' hgood
  · exact ten_weight_above_cutoff_9 k i hk hkp hi hi' hgood
  · exact ten_weight_above_cutoff_10 k i hk hkp hi hi' hgood
  · exact ten_weight_above_cutoff_11 k i hk hkp hi hi' hgood
  · exact ten_weight_above_cutoff_12 k i hk hkp hi hi' hgood
  · exact ten_weight_above_cutoff_13 k i hk hkp hi hi' hgood

/-- A single exact-degree theorem covering all ten-factor tail and initial-zero regions. -/
theorem polynomial_degree_eq_p_add_ten_goodman_cutoff (P : Polynomial ℂ) (p : ℕ)
    (hp : 7 ≤ p) (hd : P.natDegree = p+10) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n)
    (hlow : ∀ k : ℕ, 0 < k → k ≤ tenBadInput p (n-p) → P.coeff k = 0) :
    ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hnd : n ≤ p+10
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 8 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 8 b n at h
    have he : p+(n-p) = n := by omega
    have hs := ten_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 ≤ tenBadInput p (n-p)
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := ten_weight_above_cutoff p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

/-- A strict violation requires a nonzero coefficient in the exceptional input block. -/
theorem polynomial_degree_eq_p_add_ten_counterexample_cutoff (P : Polynomial ℂ) (p : ℕ)
    (hp : 7 ≤ p) (hd : P.natDegree = p+10) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) :
    ∃ k : ℕ, 0 < k ∧ k ≤ tenBadInput p (n-p) ∧ P.coeff k ≠ 0 := by
  by_contra h
  have hz : ∀ k : ℕ, 0 < k → k ≤ tenBadInput p (n-p) → P.coeff k = 0 := by
    intro k hk hkp
    by_contra hne
    exact h ⟨k,hk,hkp,hne⟩
  exact (not_lt_of_ge (polynomial_degree_eq_p_add_ten_goodman_cutoff P p hp hd h0 hv n hn hz)) hbad

end Goodman
end
end
