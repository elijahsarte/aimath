module

public import Goodman.Global.ElevenNearCutoff

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_8_degree_19_row_1_balanced (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 387430*‖P.coeff 1‖+148132*‖P.coeff 2‖+48968*‖P.coeff 3‖+13343*‖P.coeff 4‖+2793*‖P.coeff 5‖+390*‖P.coeff 6‖+19*‖P.coeff 7‖ ≤ 5*‖P.coeff 8‖) :
    ‖P.coeff 9‖ ≤ bound 8 9 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 9 (by omega) hder hv 9 (by omega)
  change ‖P.coeff 9‖ ≤ pairBlockEnvelope 8 9 b (8+1) at h
  rw [eleven_pair_block_sum b 8 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_8_degree_19_row_2_balanced (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 950726*‖P.coeff 1‖+326512*‖P.coeff 2‖+75084*‖P.coeff 3‖+1973*‖P.coeff 4‖ ≤ 7028*‖P.coeff 5‖+3228*‖P.coeff 6‖+736*‖P.coeff 7‖+81*‖P.coeff 8‖) :
    ‖P.coeff 10‖ ≤ bound 8 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 9 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 8 9 b (8+2) at h
  rw [eleven_pair_block_sum b 8 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_8_degree_19_row_3_balanced (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 1861746*‖P.coeff 1‖+237014*‖P.coeff 2‖ ≤ 277650*‖P.coeff 3‖+263487*‖P.coeff 4‖+128037*‖P.coeff 5‖+39258*‖P.coeff 6‖+7307*‖P.coeff 7‖+651*‖P.coeff 8‖) :
    ‖P.coeff 11‖ ≤ bound 8 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 9 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 8 9 b (8+3) at h
  rw [eleven_pair_block_sum b 8 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_8_degree_19_row_4_balanced (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 755283*‖P.coeff 1‖ ≤ 1232145*‖P.coeff 2‖+1496841*‖P.coeff 3‖+968511*‖P.coeff 4‖+415974*‖P.coeff 5‖+119486*‖P.coeff 6‖+21138*‖P.coeff 7‖+1773*‖P.coeff 8‖) :
    ‖P.coeff 12‖ ≤ bound 8 12 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 9 (by omega) hder hv 12 (by omega)
  change ‖P.coeff 12‖ ≤ pairBlockEnvelope 8 9 b (8+4) at h
  rw [eleven_pair_block_sum b 8 (by omega) hb0 4 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- A single first-row balance suffices for all eleven-factor rows. -/
theorem valence_8_degree_19_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 387430*‖P.coeff 1‖+148132*‖P.coeff 2‖+48968*‖P.coeff 3‖+13343*‖P.coeff 4‖+2793*‖P.coeff 5‖+390*‖P.coeff 6‖+19*‖P.coeff 7‖ ≤ 5*‖P.coeff 8‖)
    (n : ℕ) (hn : 8 < n) : ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases he : n = 9
  · subst n
    exact valence_8_degree_19_row_1_balanced P hd h0 hv hb
  by_cases he : n = 10
  · subst n
    have hb' : 950726*‖P.coeff 1‖+326512*‖P.coeff 2‖+75084*‖P.coeff 3‖+1973*‖P.coeff 4‖ ≤ 7028*‖P.coeff 5‖+3228*‖P.coeff 6‖+736*‖P.coeff 7‖+81*‖P.coeff 8‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    exact valence_8_degree_19_row_2_balanced P hd h0 hv hb'
  by_cases he : n = 11
  · subst n
    have hb' : 1861746*‖P.coeff 1‖+237014*‖P.coeff 2‖ ≤ 277650*‖P.coeff 3‖+263487*‖P.coeff 4‖+128037*‖P.coeff 5‖+39258*‖P.coeff 6‖+7307*‖P.coeff 7‖+651*‖P.coeff 8‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    exact valence_8_degree_19_row_3_balanced P hd h0 hv hb'
  by_cases he : n = 12
  · subst n
    have hb' : 755283*‖P.coeff 1‖ ≤ 1232145*‖P.coeff 2‖+1496841*‖P.coeff 3‖+968511*‖P.coeff 4‖+415974*‖P.coeff 5‖+119486*‖P.coeff 6‖+21138*‖P.coeff 7‖+1773*‖P.coeff 8‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    exact valence_8_degree_19_row_4_balanced P hd h0 hv hb'
  have hc : elevenBadInput 8 (n-8) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-8 = j+5 := ⟨n-8-5,by omega⟩
    exact congrArg (elevenBadInput 8) hj
  apply polynomial_degree_eq_p_add_eleven_goodman_cutoff P 8 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any counterexample at this exact degree violates the first balance. -/
theorem valence_8_degree_19_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (n : ℕ) (hn : 8 < n) (hbad : bound 8 n P.coeff < ‖P.coeff n‖) :
    5*‖P.coeff 8‖ < 387430*‖P.coeff 1‖+148132*‖P.coeff 2‖+48968*‖P.coeff 3‖+13343*‖P.coeff 4‖+2793*‖P.coeff 5‖+390*‖P.coeff 6‖+19*‖P.coeff 7‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_8_degree_19_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_9_degree_20_row_1_balanced (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 891108*‖P.coeff 1‖+367098*‖P.coeff 2‖+131948*‖P.coeff 3‖+39652*‖P.coeff 4‖+9399*‖P.coeff 5‖+1586*‖P.coeff 6‖+136*‖P.coeff 7‖ ≤ 14*‖P.coeff 8‖+7*‖P.coeff 9‖) :
    ‖P.coeff 10‖ ≤ bound 9 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 9 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 9 9 b (9+1) at h
  rw [eleven_pair_block_sum b 9 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_9_degree_20_row_2_balanced (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 985785*‖P.coeff 1‖+304003*‖P.coeff 2‖+25352*‖P.coeff 3‖ ≤ 42426*‖P.coeff 4‖+33056*‖P.coeff 5‖+13978*‖P.coeff 6‖+3824*‖P.coeff 7‖+656*‖P.coeff 8‖+58*‖P.coeff 9‖) :
    ‖P.coeff 11‖ ≤ bound 9 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 9 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 9 9 b (9+2) at h
  rw [eleven_pair_block_sum b 9 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_9_degree_20_row_3_balanced (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 2800116*‖P.coeff 1‖ ≤ 1211922*‖P.coeff 2‖+2259130*‖P.coeff 3‖+1734057*‖P.coeff 4‖+886383*‖P.coeff 5‖+320222*‖P.coeff 6‖+79974*‖P.coeff 7‖+12627*‖P.coeff 8‖+975*‖P.coeff 9‖) :
    ‖P.coeff 12‖ ≤ bound 9 12 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 9 (by omega) hder hv 12 (by omega)
  change ‖P.coeff 12‖ ≤ pairBlockEnvelope 9 9 b (9+3) at h
  rw [eleven_pair_block_sum b 9 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- A single first-row balance suffices for all eleven-factor rows. -/
theorem valence_9_degree_20_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 891108*‖P.coeff 1‖+367098*‖P.coeff 2‖+131948*‖P.coeff 3‖+39652*‖P.coeff 4‖+9399*‖P.coeff 5‖+1586*‖P.coeff 6‖+136*‖P.coeff 7‖ ≤ 14*‖P.coeff 8‖+7*‖P.coeff 9‖)
    (n : ℕ) (hn : 9 < n) : ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  by_cases he : n = 10
  · subst n
    exact valence_9_degree_20_row_1_balanced P hd h0 hv hb
  by_cases he : n = 11
  · subst n
    have hb' : 985785*‖P.coeff 1‖+304003*‖P.coeff 2‖+25352*‖P.coeff 3‖ ≤ 42426*‖P.coeff 4‖+33056*‖P.coeff 5‖+13978*‖P.coeff 6‖+3824*‖P.coeff 7‖+656*‖P.coeff 8‖+58*‖P.coeff 9‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    exact valence_9_degree_20_row_2_balanced P hd h0 hv hb'
  by_cases he : n = 12
  · subst n
    have hb' : 2800116*‖P.coeff 1‖ ≤ 1211922*‖P.coeff 2‖+2259130*‖P.coeff 3‖+1734057*‖P.coeff 4‖+886383*‖P.coeff 5‖+320222*‖P.coeff 6‖+79974*‖P.coeff 7‖+12627*‖P.coeff 8‖+975*‖P.coeff 9‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    exact valence_9_degree_20_row_3_balanced P hd h0 hv hb'
  have hc : elevenBadInput 9 (n-9) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-9 = j+4 := ⟨n-9-4,by omega⟩
    exact congrArg (elevenBadInput 9) hj
  apply polynomial_degree_eq_p_add_eleven_goodman_cutoff P 9 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any counterexample at this exact degree violates the first balance. -/
theorem valence_9_degree_20_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (n : ℕ) (hn : 9 < n) (hbad : bound 9 n P.coeff < ‖P.coeff n‖) :
    14*‖P.coeff 8‖+7*‖P.coeff 9‖ < 891108*‖P.coeff 1‖+367098*‖P.coeff 2‖+131948*‖P.coeff 3‖+39652*‖P.coeff 4‖+9399*‖P.coeff 5‖+1586*‖P.coeff 6‖+136*‖P.coeff 7‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_9_degree_20_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_10_degree_21_row_1_balanced (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 1893336*‖P.coeff 1‖+817464*‖P.coeff 2‖+305082*‖P.coeff 3‖+93188*‖P.coeff 4‖+21241*‖P.coeff 5‖+2787*‖P.coeff 6‖ ≤ 162*‖P.coeff 7‖+186*‖P.coeff 8‖+51*‖P.coeff 9‖+9*‖P.coeff 10‖) :
    ‖P.coeff 11‖ ≤ bound 10 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 10 9 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 10 9 b (10+1) at h
  rw [eleven_pair_block_sum b 10 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_10_degree_21_row_2_balanced (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 3548966*‖P.coeff 1‖+585900*‖P.coeff 2‖ ≤ 570298*‖P.coeff 3‖+690581*‖P.coeff 4‖+438708*‖P.coeff 5‖+193697*‖P.coeff 6‖+61796*‖P.coeff 7‖+13899*‖P.coeff 8‖+2032*‖P.coeff 9‖+155*‖P.coeff 10‖) :
    ‖P.coeff 12‖ ≤ bound 10 12 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 10 9 (by omega) hder hv 12 (by omega)
  change ‖P.coeff 12‖ ≤ pairBlockEnvelope 10 9 b (10+2) at h
  rw [eleven_pair_block_sum b 10 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_10_degree_21_row_3_balanced (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 61534*‖P.coeff 1‖ ≤ 10982940*‖P.coeff 2‖+13028877*‖P.coeff 3‖+9734794*‖P.coeff 4‖+5317742*‖P.coeff 5‖+2182923*‖P.coeff 6‖+665091*‖P.coeff 7‖+143834*‖P.coeff 8‖+19998*‖P.coeff 9‖+1375*‖P.coeff 10‖) :
    ‖P.coeff 13‖ ≤ bound 10 13 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 10 9 (by omega) hder hv 13 (by omega)
  change ‖P.coeff 13‖ ≤ pairBlockEnvelope 10 9 b (10+3) at h
  rw [eleven_pair_block_sum b 10 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- A single first-row balance suffices for all eleven-factor rows. -/
theorem valence_10_degree_21_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 1893336*‖P.coeff 1‖+817464*‖P.coeff 2‖+305082*‖P.coeff 3‖+93188*‖P.coeff 4‖+21241*‖P.coeff 5‖+2787*‖P.coeff 6‖ ≤ 162*‖P.coeff 7‖+186*‖P.coeff 8‖+51*‖P.coeff 9‖+9*‖P.coeff 10‖)
    (n : ℕ) (hn : 10 < n) : ‖P.coeff n‖ ≤ bound 10 n P.coeff := by
  by_cases he : n = 11
  · subst n
    exact valence_10_degree_21_row_1_balanced P hd h0 hv hb
  by_cases he : n = 12
  · subst n
    have hb' : 3548966*‖P.coeff 1‖+585900*‖P.coeff 2‖ ≤ 570298*‖P.coeff 3‖+690581*‖P.coeff 4‖+438708*‖P.coeff 5‖+193697*‖P.coeff 6‖+61796*‖P.coeff 7‖+13899*‖P.coeff 8‖+2032*‖P.coeff 9‖+155*‖P.coeff 10‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    exact valence_10_degree_21_row_2_balanced P hd h0 hv hb'
  by_cases he : n = 13
  · subst n
    have hb' : 61534*‖P.coeff 1‖ ≤ 10982940*‖P.coeff 2‖+13028877*‖P.coeff 3‖+9734794*‖P.coeff 4‖+5317742*‖P.coeff 5‖+2182923*‖P.coeff 6‖+665091*‖P.coeff 7‖+143834*‖P.coeff 8‖+19998*‖P.coeff 9‖+1375*‖P.coeff 10‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    exact valence_10_degree_21_row_3_balanced P hd h0 hv hb'
  have hc : elevenBadInput 10 (n-10) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-10 = j+4 := ⟨n-10-4,by omega⟩
    exact congrArg (elevenBadInput 10) hj
  apply polynomial_degree_eq_p_add_eleven_goodman_cutoff P 10 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any counterexample at this exact degree violates the first balance. -/
theorem valence_10_degree_21_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (n : ℕ) (hn : 10 < n) (hbad : bound 10 n P.coeff < ‖P.coeff n‖) :
    162*‖P.coeff 7‖+186*‖P.coeff 8‖+51*‖P.coeff 9‖+9*‖P.coeff 10‖ < 1893336*‖P.coeff 1‖+817464*‖P.coeff 2‖+305082*‖P.coeff 3‖+93188*‖P.coeff 4‖+21241*‖P.coeff 5‖+2787*‖P.coeff 6‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_10_degree_21_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_11_degree_22_row_1_balanced (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (hb : 3735830*‖P.coeff 1‖+1625246*‖P.coeff 2‖+581028*‖P.coeff 3‖+147135*‖P.coeff 4‖+10994*‖P.coeff 5‖ ≤ 12142*‖P.coeff 6‖+7643*‖P.coeff 7‖+2591*‖P.coeff 8‖+584*‖P.coeff 9‖+92*‖P.coeff 10‖+11*‖P.coeff 11‖) :
    ‖P.coeff 12‖ ≤ bound 11 12 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 11 9 (by omega) hder hv 12 (by omega)
  change ‖P.coeff 12‖ ≤ pairBlockEnvelope 11 9 b (11+1) at h
  rw [eleven_pair_block_sum b 11 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_11_degree_22_row_2_balanced (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (hb : 4782536*‖P.coeff 1‖ ≤ 2022138*‖P.coeff 2‖+4370535*‖P.coeff 3‖+3900922*‖P.coeff 4‖+2431551*‖P.coeff 5‖+1148340*‖P.coeff 6‖+416073*‖P.coeff 7‖+113716*‖P.coeff 8‖+22425*‖P.coeff 9‖+2912*‖P.coeff 10‖+198*‖P.coeff 11‖) :
    ‖P.coeff 13‖ ≤ bound 11 13 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 11 9 (by omega) hder hv 13 (by omega)
  change ‖P.coeff 13‖ ≤ pairBlockEnvelope 11 9 b (11+2) at h
  rw [eleven_pair_block_sum b 11 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- A single first-row balance suffices for all eleven-factor rows. -/
theorem valence_11_degree_22_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (hb : 3735830*‖P.coeff 1‖+1625246*‖P.coeff 2‖+581028*‖P.coeff 3‖+147135*‖P.coeff 4‖+10994*‖P.coeff 5‖ ≤ 12142*‖P.coeff 6‖+7643*‖P.coeff 7‖+2591*‖P.coeff 8‖+584*‖P.coeff 9‖+92*‖P.coeff 10‖+11*‖P.coeff 11‖)
    (n : ℕ) (hn : 11 < n) : ‖P.coeff n‖ ≤ bound 11 n P.coeff := by
  by_cases he : n = 12
  · subst n
    exact valence_11_degree_22_row_1_balanced P hd h0 hv hb
  by_cases he : n = 13
  · subst n
    have hb' : 4782536*‖P.coeff 1‖ ≤ 2022138*‖P.coeff 2‖+4370535*‖P.coeff 3‖+3900922*‖P.coeff 4‖+2431551*‖P.coeff 5‖+1148340*‖P.coeff 6‖+416073*‖P.coeff 7‖+113716*‖P.coeff 8‖+22425*‖P.coeff 9‖+2912*‖P.coeff 10‖+198*‖P.coeff 11‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    exact valence_11_degree_22_row_2_balanced P hd h0 hv hb'
  have hc : elevenBadInput 11 (n-11) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-11 = j+3 := ⟨n-11-3,by omega⟩
    exact congrArg (elevenBadInput 11) hj
  apply polynomial_degree_eq_p_add_eleven_goodman_cutoff P 11 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any counterexample at this exact degree violates the first balance. -/
theorem valence_11_degree_22_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (n : ℕ) (hn : 11 < n) (hbad : bound 11 n P.coeff < ‖P.coeff n‖) :
    12142*‖P.coeff 6‖+7643*‖P.coeff 7‖+2591*‖P.coeff 8‖+584*‖P.coeff 9‖+92*‖P.coeff 10‖+11*‖P.coeff 11‖ < 3735830*‖P.coeff 1‖+1625246*‖P.coeff 2‖+581028*‖P.coeff 3‖+147135*‖P.coeff 4‖+10994*‖P.coeff 5‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_11_degree_22_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_12_degree_23_row_1_balanced (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (hb : 6810976*‖P.coeff 1‖+2755202*‖P.coeff 2‖+726337*‖P.coeff 3‖ ≤ 53496*‖P.coeff 4‖+208583*‖P.coeff 5‖+148396*‖P.coeff 6‖+68814*‖P.coeff 7‖+23329*‖P.coeff 8‖+5857*‖P.coeff 9‖+1066*‖P.coeff 10‖+137*‖P.coeff 11‖+13*‖P.coeff 12‖) :
    ‖P.coeff 13‖ ≤ bound 12 13 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 12 9 (by omega) hder hv 13 (by omega)
  change ‖P.coeff 13‖ ≤ pairBlockEnvelope 12 9 b (12+1) at h
  rw [eleven_pair_block_sum b 12 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 5000000 in
/-- Exact signed deficit of the indicated eleven-factor row. -/
theorem valence_12_degree_23_row_2_balanced (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (hb : 139870*‖P.coeff 1‖ ≤ 17526751*‖P.coeff 2‖+22634554*‖P.coeff 3‖+18998236*‖P.coeff 4‖+12134554*‖P.coeff 5‖+6132941*‖P.coeff 6‖+2467988*‖P.coeff 7‖+782187*‖P.coeff 8‖+190100*‖P.coeff 9‖+33718*‖P.coeff 10‖+3968*‖P.coeff 11‖+245*‖P.coeff 12‖) :
    ‖P.coeff 14‖ ≤ bound 12 14 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 12 9 (by omega) hder hv 14 (by omega)
  change ‖P.coeff 14‖ ≤ pairBlockEnvelope 12 9 b (12+2) at h
  rw [eleven_pair_block_sum b 12 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [elevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- A single first-row balance suffices for all eleven-factor rows. -/
theorem valence_12_degree_23_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (hb : 6810976*‖P.coeff 1‖+2755202*‖P.coeff 2‖+726337*‖P.coeff 3‖ ≤ 53496*‖P.coeff 4‖+208583*‖P.coeff 5‖+148396*‖P.coeff 6‖+68814*‖P.coeff 7‖+23329*‖P.coeff 8‖+5857*‖P.coeff 9‖+1066*‖P.coeff 10‖+137*‖P.coeff 11‖+13*‖P.coeff 12‖)
    (n : ℕ) (hn : 12 < n) : ‖P.coeff n‖ ≤ bound 12 n P.coeff := by
  by_cases he : n = 13
  · subst n
    exact valence_12_degree_23_row_1_balanced P hd h0 hv hb
  by_cases he : n = 14
  · subst n
    have hb' : 139870*‖P.coeff 1‖ ≤ 17526751*‖P.coeff 2‖+22634554*‖P.coeff 3‖+18998236*‖P.coeff 4‖+12134554*‖P.coeff 5‖+6132941*‖P.coeff 6‖+2467988*‖P.coeff 7‖+782187*‖P.coeff 8‖+190100*‖P.coeff 9‖+33718*‖P.coeff 10‖+3968*‖P.coeff 11‖+245*‖P.coeff 12‖ := by
      linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11), norm_nonneg (P.coeff 12)]
    exact valence_12_degree_23_row_2_balanced P hd h0 hv hb'
  have hc : elevenBadInput 12 (n-12) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-12 = j+3 := ⟨n-12-3,by omega⟩
    exact congrArg (elevenBadInput 12) hj
  apply polynomial_degree_eq_p_add_eleven_goodman_cutoff P 12 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any counterexample at this exact degree violates the first balance. -/
theorem valence_12_degree_23_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (n : ℕ) (hn : 12 < n) (hbad : bound 12 n P.coeff < ‖P.coeff n‖) :
    53496*‖P.coeff 4‖+208583*‖P.coeff 5‖+148396*‖P.coeff 6‖+68814*‖P.coeff 7‖+23329*‖P.coeff 8‖+5857*‖P.coeff 9‖+1066*‖P.coeff 10‖+137*‖P.coeff 11‖+13*‖P.coeff 12‖ < 6810976*‖P.coeff 1‖+2755202*‖P.coeff 2‖+726337*‖P.coeff 3‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_12_degree_23_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

end Goodman
end
end
