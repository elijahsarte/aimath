module

public import Goodman.Global.ElevenNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 12000000 in
/-- Every eleven-factor row after the first is dominated at valence 13. -/
theorem eleven_pair_weight_tail_13 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 13)
    (hi : 2 ≤ i) (hi' : i ≤ 11) :
    elevenPairWeight ((13 : ℝ)+1-k) i ≤ D 13 k (13+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
/-- Exact signed first-row deficit, at degree 24. -/
theorem valence_13_degree_24_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 24)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (hb : 11141896*‖P.coeff 1‖+3207911*‖P.coeff 2‖ ≤ 657768*‖P.coeff 3‖+1797338*‖P.coeff 4‖+1558846*‖P.coeff 5‖+939753*‖P.coeff 6‖+436816*‖P.coeff 7‖+160124*‖P.coeff 8‖+46029*‖P.coeff 9‖+10132*‖P.coeff 10‖+1640*‖P.coeff 11‖+186*‖P.coeff 12‖+15*‖P.coeff 13‖) :
    ‖P.coeff 14‖ ≤ bound 13 14 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 13 9 (by omega) hder hv 14 (by omega)
  change ‖P.coeff 14‖ ≤ pairBlockEnvelope 13 9 b (13+1) at h
  rw [eleven_pair_block_sum b 13 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Unconditional tail rows at the exact eleven-factor degree. -/
theorem valence_13_degree_24_goodman_tail_exact (P : Polynomial ℂ) (hd : P.natDegree = 24)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (n : ℕ) (hn : 13+2 ≤ n) : ‖P.coeff n‖ ≤ bound 13 n P.coeff := by
  by_cases hnd : n ≤ 24
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 13 9 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 13 9 b n at h
    have he' : 13+(n-13) = n := by omega
    have hs := eleven_pair_block_sum b 13 (by omega) hb0 (n-13) (by omega) (by omega)
    rw [he'] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 13 := by have hh := Finset.mem_range.mp hj; omega
    have hw := eleven_pair_weight_tail_13 (j+1) (n-13) (by omega) hjp (by omega) (by omega)
    rw [he'] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 13 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- The first balance suffices for every coefficient. -/
theorem valence_13_degree_24_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 24)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (hb : 11141896*‖P.coeff 1‖+3207911*‖P.coeff 2‖ ≤ 657768*‖P.coeff 3‖+1797338*‖P.coeff 4‖+1558846*‖P.coeff 5‖+939753*‖P.coeff 6‖+436816*‖P.coeff 7‖+160124*‖P.coeff 8‖+46029*‖P.coeff 9‖+10132*‖P.coeff 10‖+1640*‖P.coeff 11‖+186*‖P.coeff 12‖+15*‖P.coeff 13‖)
    (n : ℕ) (hn : 13 < n) : ‖P.coeff n‖ ≤ bound 13 n P.coeff := by
  by_cases he : n = 14
  · subst n
    exact valence_13_degree_24_first_balanced P hd h0 hv hb
  exact valence_13_degree_24_goodman_tail_exact P hd h0 hv n (by omega)

/-- Strict violation requires a positive signed deficit. -/
theorem valence_13_degree_24_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 24)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (n : ℕ) (hn : 13 < n) (hbad : bound 13 n P.coeff < ‖P.coeff n‖) :
    n = 14 ∧ 657768*‖P.coeff 3‖+1797338*‖P.coeff 4‖+1558846*‖P.coeff 5‖+939753*‖P.coeff 6‖+436816*‖P.coeff 7‖+160124*‖P.coeff 8‖+46029*‖P.coeff 9‖+10132*‖P.coeff 10‖+1640*‖P.coeff 11‖+186*‖P.coeff 12‖+15*‖P.coeff 13‖ < 11141896*‖P.coeff 1‖+3207911*‖P.coeff 2‖ := by
  have he : n = 14 := by
    by_contra hne
    exact (not_lt_of_ge (valence_13_degree_24_goodman_tail_exact P hd h0 hv n (by omega))) hbad
  refine ⟨he,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_13_degree_24_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 12000000 in
/-- Every eleven-factor row after the first is dominated at valence 14. -/
theorem eleven_pair_weight_tail_14 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 14)
    (hi : 2 ≤ i) (hi' : i ≤ 11) :
    elevenPairWeight ((14 : ℝ)+1-k) i ≤ D 14 k (14+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
/-- Exact signed first-row deficit, at degree 25. -/
theorem valence_14_degree_25_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 25)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 14 P.eval)
    (hb : 14579481*‖P.coeff 1‖ ≤ 2151644*‖P.coeff 2‖+9744769*‖P.coeff 3‖+10623438*‖P.coeff 4‖+8062883*‖P.coeff 5‖+4814956*‖P.coeff 6‖+2339073*‖P.coeff 7‖+930556*‖P.coeff 8‖+301109*‖P.coeff 9‖+77853*‖P.coeff 10‖+15604*‖P.coeff 11‖+2314*‖P.coeff 12‖+239*‖P.coeff 13‖+17*‖P.coeff 14‖) :
    ‖P.coeff 15‖ ≤ bound 14 15 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 14 9 (by omega) hder hv 15 (by omega)
  change ‖P.coeff 15‖ ≤ pairBlockEnvelope 14 9 b (14+1) at h
  rw [eleven_pair_block_sum b 14 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Unconditional tail rows at the exact eleven-factor degree. -/
theorem valence_14_degree_25_goodman_tail_exact (P : Polynomial ℂ) (hd : P.natDegree = 25)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 14 P.eval)
    (n : ℕ) (hn : 14+2 ≤ n) : ‖P.coeff n‖ ≤ bound 14 n P.coeff := by
  by_cases hnd : n ≤ 25
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 14 9 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 14 9 b n at h
    have he' : 14+(n-14) = n := by omega
    have hs := eleven_pair_block_sum b 14 (by omega) hb0 (n-14) (by omega) (by omega)
    rw [he'] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 14 := by have hh := Finset.mem_range.mp hj; omega
    have hw := eleven_pair_weight_tail_14 (j+1) (n-14) (by omega) hjp (by omega) (by omega)
    rw [he'] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 14 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- The first balance suffices for every coefficient. -/
theorem valence_14_degree_25_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 25)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 14 P.eval)
    (hb : 14579481*‖P.coeff 1‖ ≤ 2151644*‖P.coeff 2‖+9744769*‖P.coeff 3‖+10623438*‖P.coeff 4‖+8062883*‖P.coeff 5‖+4814956*‖P.coeff 6‖+2339073*‖P.coeff 7‖+930556*‖P.coeff 8‖+301109*‖P.coeff 9‖+77853*‖P.coeff 10‖+15604*‖P.coeff 11‖+2314*‖P.coeff 12‖+239*‖P.coeff 13‖+17*‖P.coeff 14‖)
    (n : ℕ) (hn : 14 < n) : ‖P.coeff n‖ ≤ bound 14 n P.coeff := by
  by_cases he : n = 15
  · subst n
    exact valence_14_degree_25_first_balanced P hd h0 hv hb
  exact valence_14_degree_25_goodman_tail_exact P hd h0 hv n (by omega)

/-- Strict violation requires a positive signed deficit. -/
theorem valence_14_degree_25_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 25)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 14 P.eval)
    (n : ℕ) (hn : 14 < n) (hbad : bound 14 n P.coeff < ‖P.coeff n‖) :
    n = 15 ∧ 2151644*‖P.coeff 2‖+9744769*‖P.coeff 3‖+10623438*‖P.coeff 4‖+8062883*‖P.coeff 5‖+4814956*‖P.coeff 6‖+2339073*‖P.coeff 7‖+930556*‖P.coeff 8‖+301109*‖P.coeff 9‖+77853*‖P.coeff 10‖+15604*‖P.coeff 11‖+2314*‖P.coeff 12‖+239*‖P.coeff 13‖+17*‖P.coeff 14‖ < 14579481*‖P.coeff 1‖ := by
  have he : n = 15 := by
    by_contra hne
    exact (not_lt_of_ge (valence_14_degree_25_goodman_tail_exact P hd h0 hv n (by omega))) hbad
  refine ⟨he,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_14_degree_25_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 12000000 in
/-- Every eleven-factor row after the first is dominated at valence 15. -/
theorem eleven_pair_weight_tail_15 (k i : ℕ) (hk : 0 < k) (hkp : k ≤ 15)
    (hi : 2 ≤ i) (hi' : i ≤ 11) :
    elevenPairWeight ((15 : ℝ)+1-k) i ≤ D 15 k (15+i) := by
  interval_cases i <;> interval_cases k <;>
    norm_num [elevenPairWeight,D,Nat.factorial]

set_option maxHeartbeats 5000000 in
/-- Exact signed first-row deficit, at degree 26. -/
theorem valence_15_degree_26_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 26)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 15 P.eval)
    (hb : 5808944*‖P.coeff 1‖ ≤ 34655124*‖P.coeff 2‖+51316214*‖P.coeff 3‖+48894334*‖P.coeff 4‖+36376308*‖P.coeff 5‖+22239968*‖P.coeff 6‖+11363446*‖P.coeff 7‖+4866858*‖P.coeff 8‖+1738090*‖P.coeff 9‖+511214*‖P.coeff 10‖+121295*‖P.coeff 11‖+22477*‖P.coeff 12‖+3096*‖P.coeff 13‖+296*‖P.coeff 14‖+19*‖P.coeff 15‖) :
    ‖P.coeff 16‖ ≤ bound 15 16 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 15 9 (by omega) hder hv 16 (by omega)
  change ‖P.coeff 16‖ ≤ pairBlockEnvelope 15 9 b (15+1) at h
  rw [eleven_pair_block_sum b 15 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Unconditional tail rows at the exact eleven-factor degree. -/
theorem valence_15_degree_26_goodman_tail_exact (P : Polynomial ℂ) (hd : P.natDegree = 26)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 15 P.eval)
    (n : ℕ) (hn : 15+2 ≤ n) : ‖P.coeff n‖ ≤ bound 15 n P.coeff := by
  by_cases hnd : n ≤ 26
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 15 9 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 15 9 b n at h
    have he' : 15+(n-15) = n := by omega
    have hs := eleven_pair_block_sum b 15 (by omega) hb0 (n-15) (by omega) (by omega)
    rw [he'] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ 15 := by have hh := Finset.mem_range.mp hj; omega
    have hw := eleven_pair_weight_tail_15 (j+1) (n-15) (by omega) hjp (by omega) (by omega)
    rw [he'] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 15 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- The first balance suffices for every coefficient. -/
theorem valence_15_degree_26_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 26)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 15 P.eval)
    (hb : 5808944*‖P.coeff 1‖ ≤ 34655124*‖P.coeff 2‖+51316214*‖P.coeff 3‖+48894334*‖P.coeff 4‖+36376308*‖P.coeff 5‖+22239968*‖P.coeff 6‖+11363446*‖P.coeff 7‖+4866858*‖P.coeff 8‖+1738090*‖P.coeff 9‖+511214*‖P.coeff 10‖+121295*‖P.coeff 11‖+22477*‖P.coeff 12‖+3096*‖P.coeff 13‖+296*‖P.coeff 14‖+19*‖P.coeff 15‖)
    (n : ℕ) (hn : 15 < n) : ‖P.coeff n‖ ≤ bound 15 n P.coeff := by
  by_cases he : n = 16
  · subst n
    exact valence_15_degree_26_first_balanced P hd h0 hv hb
  exact valence_15_degree_26_goodman_tail_exact P hd h0 hv n (by omega)

/-- Strict violation requires a positive signed deficit. -/
theorem valence_15_degree_26_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 26)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 15 P.eval)
    (n : ℕ) (hn : 15 < n) (hbad : bound 15 n P.coeff < ‖P.coeff n‖) :
    n = 16 ∧ 34655124*‖P.coeff 2‖+51316214*‖P.coeff 3‖+48894334*‖P.coeff 4‖+36376308*‖P.coeff 5‖+22239968*‖P.coeff 6‖+11363446*‖P.coeff 7‖+4866858*‖P.coeff 8‖+1738090*‖P.coeff 9‖+511214*‖P.coeff 10‖+121295*‖P.coeff 11‖+22477*‖P.coeff 12‖+3096*‖P.coeff 13‖+296*‖P.coeff 14‖+19*‖P.coeff 15‖ < 5808944*‖P.coeff 1‖ := by
  have he : n = 16 := by
    by_contra hne
    exact (not_lt_of_ge (valence_15_degree_26_goodman_tail_exact P hd h0 hv n (by omega))) hbad
  refine ⟨he,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_15_degree_26_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

end Goodman
end
end
