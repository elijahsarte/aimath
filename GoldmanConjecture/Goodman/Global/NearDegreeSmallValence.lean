module

public import Goodman.Global.NearDegreeTwoDeficits

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_3_degree_9_goodman_tail_4_weights (k i : ℕ) (hk : 1 ≤ k) (hkp : k ≤ 3)
    (hi : 4 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight ((3 : ℝ)+1-k) i ≤ D 3 k (3+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [sixPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_3_degree_9_goodman_tail_4 (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (n : ℕ) (hn : 7 ≤ n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases hnd : n ≤ 9
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 3 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 3 4 b n at h
    have he : 3+(n-3) = n := by omega
    have hs := six_pair_block_sum b 3 (by omega) hb (n-3) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 3 := by have hh := Finset.mem_range.mp hj; omega
    have hw := valence_3_degree_9_goodman_tail_4_weights (j+1) (n-3) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 3 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_4_degree_10_goodman_tail_3_weights (k i : ℕ) (hk : 1 ≤ k) (hkp : k ≤ 4)
    (hi : 3 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight ((4 : ℝ)+1-k) i ≤ D 4 k (4+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [sixPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_4_degree_10_goodman_tail_3 (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (n : ℕ) (hn : 7 ≤ n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases hnd : n ≤ 10
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 4 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 4 4 b n at h
    have he : 4+(n-4) = n := by omega
    have hs := six_pair_block_sum b 4 (by omega) hb (n-4) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 4 := by have hh := Finset.mem_range.mp hj; omega
    have hw := valence_4_degree_10_goodman_tail_3_weights (j+1) (n-4) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 4 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_5_degree_11_goodman_tail_3_weights (k i : ℕ) (hk : 1 ≤ k) (hkp : k ≤ 5)
    (hi : 3 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight ((5 : ℝ)+1-k) i ≤ D 5 k (5+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [sixPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_5_degree_11_goodman_tail_3 (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 8 ≤ n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 11
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 5 4 b n at h
    have he : 5+(n-5) = n := by omega
    have hs := six_pair_block_sum b 5 (by omega) hb (n-5) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 5 := by have hh := Finset.mem_range.mp hj; omega
    have hw := valence_5_degree_11_goodman_tail_3_weights (j+1) (n-5) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_4_degree_11_goodman_tail_4_weights (k i : ℕ) (hk : 1 ≤ k) (hkp : k ≤ 4)
    (hi : 4 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight ((4 : ℝ)+1-k) i ≤ D 4 k (4+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_4_degree_11_goodman_tail_4 (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (n : ℕ) (hn : 8 ≤ n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases hnd : n ≤ 11
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 4 5 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 4 5 b n at h
    have he : 4+(n-4) = n := by omega
    have hs := seven_pair_block_sum b 4 (by omega) hb (n-4) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 4 := by have hh := Finset.mem_range.mp hj; omega
    have hw := valence_4_degree_11_goodman_tail_4_weights (j+1) (n-4) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 4 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_5_degree_12_goodman_tail_3_weights (k i : ℕ) (hk : 1 ≤ k) (hkp : k ≤ 5)
    (hi : 3 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight ((5 : ℝ)+1-k) i ≤ D 5 k (5+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_5_degree_12_goodman_tail_3 (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 8 ≤ n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 12
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 5 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 5 5 b n at h
    have he : 5+(n-5) = n := by omega
    have hs := seven_pair_block_sum b 5 (by omega) hb (n-5) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 5 := by have hh := Finset.mem_range.mp hj; omega
    have hw := valence_5_degree_12_goodman_tail_3_weights (j+1) (n-5) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_5_degree_13_goodman_tail_4_weights (k i : ℕ) (hk : 1 ≤ k) (hkp : k ≤ 5)
    (hi : 4 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight ((5 : ℝ)+1-k) i ≤ D 5 k (5+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_5_degree_13_goodman_tail_4 (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 9 ≤ n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 13
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 6 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 5 6 b n at h
    have he : 5+(n-5) = n := by omega
    have hs := eight_pair_block_sum b 5 (by omega) hb (n-5) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 5 := by have hh := Finset.mem_range.mp hj; omega
    have hw := valence_5_degree_13_goodman_tail_4_weights (j+1) (n-5) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_3_degree_9_goodman_initial_3_weights (k i : ℕ) (hk : 3 ≤ k) (hkp : k ≤ 3)
    (hi : 1 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight ((3 : ℝ)+1-k) i ≤ D 3 k (3+i) := by
  have he : k = 3 := by omega
  subst k
  interval_cases i <;> norm_num [sixPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_3_degree_9_goodman_initial_3 (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 3 → P.coeff j = 0) (hv : AtMostValent 3 P.eval)
    (n : ℕ) (hn : 4 ≤ n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases hnd : n ≤ 9
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 3 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 3 4 b n at h
    have he : 3+(n-3) = n := by omega
    have hs := six_pair_block_sum b 3 (by omega) hb (n-3) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 3 := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 < 3
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := valence_3_degree_9_goodman_initial_3_weights (j+1) (n-3) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 3 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_4_degree_10_goodman_initial_4_weights (k i : ℕ) (hk : 4 ≤ k) (hkp : k ≤ 4)
    (hi : 1 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight ((4 : ℝ)+1-k) i ≤ D 4 k (4+i) := by
  have he : k = 4 := by omega
  subst k
  interval_cases i <;> norm_num [sixPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_4_degree_10_goodman_initial_4 (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 4 → P.coeff j = 0) (hv : AtMostValent 4 P.eval)
    (n : ℕ) (hn : 5 ≤ n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases hnd : n ≤ 10
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 4 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 4 4 b n at h
    have he : 4+(n-4) = n := by omega
    have hs := six_pair_block_sum b 4 (by omega) hb (n-4) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 4 := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 < 4
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := valence_4_degree_10_goodman_initial_4_weights (j+1) (n-4) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 4 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_5_degree_11_goodman_initial_3_weights (k i : ℕ) (hk : 3 ≤ k) (hkp : k ≤ 5)
    (hi : 1 ≤ i) (hi' : i ≤ 6) :
    sixPairWeight ((5 : ℝ)+1-k) i ≤ D 5 k (5+i) := by
  interval_cases k <;> interval_cases i <;> norm_num [sixPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_5_degree_11_goodman_initial_3 (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 3 → P.coeff j = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 6 ≤ n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 11
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 4 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 5 4 b n at h
    have he : 5+(n-5) = n := by omega
    have hs := six_pair_block_sum b 5 (by omega) hb (n-5) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 5 := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 < 3
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := valence_5_degree_11_goodman_initial_3_weights (j+1) (n-5) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_4_degree_11_goodman_initial_4_weights (k i : ℕ) (hk : 4 ≤ k) (hkp : k ≤ 4)
    (hi : 1 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight ((4 : ℝ)+1-k) i ≤ D 4 k (4+i) := by
  have he : k = 4 := by omega
  subst k
  interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_4_degree_11_goodman_initial_4 (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 4 → P.coeff j = 0) (hv : AtMostValent 4 P.eval)
    (n : ℕ) (hn : 5 ≤ n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases hnd : n ≤ 11
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 4 5 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 4 5 b n at h
    have he : 4+(n-4) = n := by omega
    have hs := seven_pair_block_sum b 4 (by omega) hb (n-4) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 4 := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 < 4
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := valence_4_degree_11_goodman_initial_4_weights (j+1) (n-4) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 4 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_5_degree_12_goodman_initial_5_weights (k i : ℕ) (hk : 5 ≤ k) (hkp : k ≤ 5)
    (hi : 1 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight ((5 : ℝ)+1-k) i ≤ D 5 k (5+i) := by
  have he : k = 5 := by omega
  subst k
  interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_5_degree_12_goodman_initial_5 (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 5 → P.coeff j = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 6 ≤ n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 12
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 5 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 5 5 b n at h
    have he : 5+(n-5) = n := by omega
    have hs := seven_pair_block_sum b 5 (by omega) hb (n-5) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 5 := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 < 5
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := valence_5_degree_12_goodman_initial_5_weights (j+1) (n-5) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact finite weight comparison. -/
theorem valence_5_degree_13_goodman_initial_5_weights (k i : ℕ) (hk : 5 ≤ k) (hkp : k ≤ 5)
    (hi : 1 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight ((5 : ℝ)+1-k) i ≤ D 5 k (5+i) := by
  have he : k = 5 := by omega
  subst k
  interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- Exact-degree coefficient bounds at a low valence. -/
theorem valence_5_degree_13_goodman_initial_5 (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 5 → P.coeff j = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 6 ≤ n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 13
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 6 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 5 6 b n at h
    have he : 5+(n-5) = n := by omega
    have hs := eight_pair_block_sum b 5 (by omega) hb (n-5) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 5 := by have hh := Finset.mem_range.mp hj; omega
    by_cases hjlow : j+1 < 5
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := valence_5_degree_13_goodman_initial_5_weights (j+1) (n-5) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

end Goodman
end
end
