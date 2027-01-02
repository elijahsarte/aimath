module

public import Goodman.Global.TenNearCutoff

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_7_degree_17_row_8_balanced (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 71610*‖P.coeff 1‖+26579*‖P.coeff 2‖+8204*‖P.coeff 3‖+1961*‖P.coeff 4‖+318*‖P.coeff 5‖+21*‖P.coeff 6‖ ≤ 4*‖P.coeff 7‖) :
    ‖P.coeff 8‖ ≤ bound 7 8 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 7 8 (by omega) hder hv 8 (by omega)
  change ‖P.coeff 8‖ ≤ pairBlockEnvelope 7 8 b (7+1) at h
  rw [ten_pair_block_sum b 7 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_7_degree_17_row_9_balanced (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 174344*‖P.coeff 1‖+54658*‖P.coeff 2‖+9331*‖P.coeff 3‖ ≤ 1460*‖P.coeff 4‖+1519*‖P.coeff 5‖+454*‖P.coeff 6‖+60*‖P.coeff 7‖) :
    ‖P.coeff 9‖ ≤ bound 7 9 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 7 8 (by omega) hder hv 9 (by omega)
  change ‖P.coeff 9‖ ≤ pairBlockEnvelope 7 8 b (7+2) at h
  rw [ten_pair_block_sum b 7 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_7_degree_17_row_10_balanced (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 314176*‖P.coeff 1‖+13183*‖P.coeff 2‖ ≤ 65912*‖P.coeff 3‖+48464*‖P.coeff 4‖+18880*‖P.coeff 5‖+4225*‖P.coeff 6‖+440*‖P.coeff 7‖) :
    ‖P.coeff 10‖ ≤ bound 7 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 7 8 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 7 8 b (7+3) at h
  rw [ten_pair_block_sum b 7 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_7_degree_17_row_11_balanced (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 150684*‖P.coeff 1‖ ≤ 519944*‖P.coeff 2‖+537697*‖P.coeff 3‖+301088*‖P.coeff 4‖+105889*‖P.coeff 5‖+22232*‖P.coeff 6‖+2170*‖P.coeff 7‖) :
    ‖P.coeff 11‖ ≤ bound 7 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 7 8 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 7 8 b (7+4) at h
  rw [ten_pair_block_sum b 7 (by omega) hb0 4 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- All exceptional row balances suffice for the complete exact-degree result. -/
theorem valence_7_degree_17_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb1 : 71610*‖P.coeff 1‖+26579*‖P.coeff 2‖+8204*‖P.coeff 3‖+1961*‖P.coeff 4‖+318*‖P.coeff 5‖+21*‖P.coeff 6‖ ≤ 4*‖P.coeff 7‖)
    (hb2 : 174344*‖P.coeff 1‖+54658*‖P.coeff 2‖+9331*‖P.coeff 3‖ ≤ 1460*‖P.coeff 4‖+1519*‖P.coeff 5‖+454*‖P.coeff 6‖+60*‖P.coeff 7‖)
    (hb3 : 314176*‖P.coeff 1‖+13183*‖P.coeff 2‖ ≤ 65912*‖P.coeff 3‖+48464*‖P.coeff 4‖+18880*‖P.coeff 5‖+4225*‖P.coeff 6‖+440*‖P.coeff 7‖)
    (hb4 : 150684*‖P.coeff 1‖ ≤ 519944*‖P.coeff 2‖+537697*‖P.coeff 3‖+301088*‖P.coeff 4‖+105889*‖P.coeff 5‖+22232*‖P.coeff 6‖+2170*‖P.coeff 7‖)
    (n : ℕ) (hn : 7 < n) : ‖P.coeff n‖ ≤ bound 7 n P.coeff := by
  by_cases he1 : n = 8
  · subst n
    exact valence_7_degree_17_row_8_balanced P hd h0 hv hb1
  by_cases he2 : n = 9
  · subst n
    exact valence_7_degree_17_row_9_balanced P hd h0 hv hb2
  by_cases he3 : n = 10
  · subst n
    exact valence_7_degree_17_row_10_balanced P hd h0 hv hb3
  by_cases he4 : n = 11
  · subst n
    exact valence_7_degree_17_row_11_balanced P hd h0 hv hb4
  have hc : tenBadInput 7 (n-7) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-7 = j+5 := ⟨n-7-5,by omega⟩
    exact congrArg (tenBadInput 7) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 7 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_8_degree_18_row_9_balanced (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 163762*‖P.coeff 1‖+65968*‖P.coeff 2‖+22393*‖P.coeff 3‖+6034*‖P.coeff 4‖+1171*‖P.coeff 5‖+124*‖P.coeff 6‖ ≤ 8*‖P.coeff 7‖+6*‖P.coeff 8‖) :
    ‖P.coeff 9‖ ≤ bound 8 9 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 8 (by omega) hder hv 9 (by omega)
  change ‖P.coeff 9‖ ≤ pairBlockEnvelope 8 8 b (8+1) at h
  rw [ten_pair_block_sum b 8 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_8_degree_18_row_10_balanced (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 353488*‖P.coeff 1‖+90260*‖P.coeff 2‖ ≤ 8510*‖P.coeff 3‖+23689*‖P.coeff 4‖+13556*‖P.coeff 5‖+4504*‖P.coeff 6‖+902*‖P.coeff 7‖+91*‖P.coeff 8‖) :
    ‖P.coeff 10‖ ≤ bound 8 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 8 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 8 8 b (8+2) at h
  rw [ten_pair_block_sum b 8 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_8_degree_18_row_11_balanced (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 404652*‖P.coeff 1‖ ≤ 357936*‖P.coeff 2‖+496885*‖P.coeff 3‖+334376*‖P.coeff 4‖+147319*‖P.coeff 5‖+43376*‖P.coeff 6‖+7914*‖P.coeff 7‖+696*‖P.coeff 8‖) :
    ‖P.coeff 11‖ ≤ bound 8 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 8 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 8 8 b (8+3) at h
  rw [ten_pair_block_sum b 8 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- All exceptional row balances suffice for the complete exact-degree result. -/
theorem valence_8_degree_18_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb1 : 163762*‖P.coeff 1‖+65968*‖P.coeff 2‖+22393*‖P.coeff 3‖+6034*‖P.coeff 4‖+1171*‖P.coeff 5‖+124*‖P.coeff 6‖ ≤ 8*‖P.coeff 7‖+6*‖P.coeff 8‖)
    (hb2 : 353488*‖P.coeff 1‖+90260*‖P.coeff 2‖ ≤ 8510*‖P.coeff 3‖+23689*‖P.coeff 4‖+13556*‖P.coeff 5‖+4504*‖P.coeff 6‖+902*‖P.coeff 7‖+91*‖P.coeff 8‖)
    (hb3 : 404652*‖P.coeff 1‖ ≤ 357936*‖P.coeff 2‖+496885*‖P.coeff 3‖+334376*‖P.coeff 4‖+147319*‖P.coeff 5‖+43376*‖P.coeff 6‖+7914*‖P.coeff 7‖+696*‖P.coeff 8‖)
    (n : ℕ) (hn : 8 < n) : ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases he1 : n = 9
  · subst n
    exact valence_8_degree_18_row_9_balanced P hd h0 hv hb1
  by_cases he2 : n = 10
  · subst n
    exact valence_8_degree_18_row_10_balanced P hd h0 hv hb2
  by_cases he3 : n = 11
  · subst n
    exact valence_8_degree_18_row_11_balanced P hd h0 hv hb3
  have hc : tenBadInput 8 (n-8) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-8 = j+4 := ⟨n-8-4,by omega⟩
    exact congrArg (tenBadInput 8) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 8 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_9_degree_19_row_10_balanced (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 341632*‖P.coeff 1‖+143430*‖P.coeff 2‖+49784*‖P.coeff 3‖+13077*‖P.coeff 4‖+2090*‖P.coeff 5‖ ≤ 36*‖P.coeff 6‖+130*‖P.coeff 7‖+41*‖P.coeff 8‖+8*‖P.coeff 9‖) :
    ‖P.coeff 10‖ ≤ bound 9 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 8 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 9 8 b (9+1) at h
  rw [ten_pair_block_sum b 9 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_9_degree_19_row_11_balanced (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 295848*‖P.coeff 1‖+5384*‖P.coeff 2‖ ≤ 92774*‖P.coeff 3‖+84223*‖P.coeff 4‖+45887*‖P.coeff 5‖+17242*‖P.coeff 6‖+4462*‖P.coeff 7‖+739*‖P.coeff 8‖+63*‖P.coeff 9‖) :
    ‖P.coeff 11‖ ≤ bound 9 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 8 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 9 8 b (9+2) at h
  rw [ten_pair_block_sum b 9 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- All exceptional row balances suffice for the complete exact-degree result. -/
theorem valence_9_degree_19_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb1 : 341632*‖P.coeff 1‖+143430*‖P.coeff 2‖+49784*‖P.coeff 3‖+13077*‖P.coeff 4‖+2090*‖P.coeff 5‖ ≤ 36*‖P.coeff 6‖+130*‖P.coeff 7‖+41*‖P.coeff 8‖+8*‖P.coeff 9‖)
    (hb2 : 295848*‖P.coeff 1‖+5384*‖P.coeff 2‖ ≤ 92774*‖P.coeff 3‖+84223*‖P.coeff 4‖+45887*‖P.coeff 5‖+17242*‖P.coeff 6‖+4462*‖P.coeff 7‖+739*‖P.coeff 8‖+63*‖P.coeff 9‖)
    (n : ℕ) (hn : 9 < n) : ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  by_cases he1 : n = 10
  · subst n
    exact valence_9_degree_19_row_10_balanced P hd h0 hv hb1
  by_cases he2 : n = 11
  · subst n
    exact valence_9_degree_19_row_11_balanced P hd h0 hv hb2
  have hc : tenBadInput 9 (n-9) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-9 = j+3 := ⟨n-9-3,by omega⟩
    exact congrArg (tenBadInput 9) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 9 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_10_degree_20_row_11_balanced (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 326372*‖P.coeff 1‖+133994*‖P.coeff 2‖+40707*‖P.coeff 3‖+5512*‖P.coeff 4‖ ≤ 2667*‖P.coeff 5‖+2261*‖P.coeff 6‖+892*‖P.coeff 7‖+226*‖P.coeff 8‖+39*‖P.coeff 9‖+5*‖P.coeff 10‖) :
    ‖P.coeff 11‖ ≤ bound 10 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 10 8 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 10 8 b (10+1) at h
  rw [ten_pair_block_sum b 10 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed weight balance for the exceptional coefficient row. -/
theorem valence_10_degree_20_row_12_balanced (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 588732*‖P.coeff 1‖ ≤ 793974*‖P.coeff 2‖+1167536*‖P.coeff 3‖+926833*‖P.coeff 4‖+522302*‖P.coeff 5‖+219359*‖P.coeff 6‖+68324*‖P.coeff 7‖+15175*‖P.coeff 8‖+2198*‖P.coeff 9‖+165*‖P.coeff 10‖) :
    ‖P.coeff 12‖ ≤ bound 10 12 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 10 8 (by omega) hder hv 12 (by omega)
  change ‖P.coeff 12‖ ≤ pairBlockEnvelope 10 8 b (10+2) at h
  rw [ten_pair_block_sum b 10 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- All exceptional row balances suffice for the complete exact-degree result. -/
theorem valence_10_degree_20_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb1 : 326372*‖P.coeff 1‖+133994*‖P.coeff 2‖+40707*‖P.coeff 3‖+5512*‖P.coeff 4‖ ≤ 2667*‖P.coeff 5‖+2261*‖P.coeff 6‖+892*‖P.coeff 7‖+226*‖P.coeff 8‖+39*‖P.coeff 9‖+5*‖P.coeff 10‖)
    (hb2 : 588732*‖P.coeff 1‖ ≤ 793974*‖P.coeff 2‖+1167536*‖P.coeff 3‖+926833*‖P.coeff 4‖+522302*‖P.coeff 5‖+219359*‖P.coeff 6‖+68324*‖P.coeff 7‖+15175*‖P.coeff 8‖+2198*‖P.coeff 9‖+165*‖P.coeff 10‖)
    (n : ℕ) (hn : 10 < n) : ‖P.coeff n‖ ≤ bound 10 n P.coeff := by
  by_cases he1 : n = 11
  · subst n
    exact valence_10_degree_20_row_11_balanced P hd h0 hv hb1
  by_cases he2 : n = 12
  · subst n
    exact valence_10_degree_20_row_12_balanced P hd h0 hv hb2
  have hc : tenBadInput 10 (n-10) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-10 = j+3 := ⟨n-10-3,by omega⟩
    exact congrArg (tenBadInput 10) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 10 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

end Goodman
end
end
