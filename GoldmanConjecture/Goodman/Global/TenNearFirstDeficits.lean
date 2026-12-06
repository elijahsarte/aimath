module

public import Goodman.Global.TenNearCutoff

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 5000000 in
/-- Exact signed first-row weight deficit. -/
theorem valence_11_degree_21_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (hb : 1125660*‖P.coeff 1‖+384654*‖P.coeff 2‖+31552*‖P.coeff 3‖ ≤ 76533*‖P.coeff 4‖+71170*‖P.coeff 5‖+38717*‖P.coeff 6‖+14952*‖P.coeff 7‖+4213*‖P.coeff 8‖+850*‖P.coeff 9‖+119*‖P.coeff 10‖+12*‖P.coeff 11‖) :
    ‖P.coeff 12‖ ≤ bound 11 12 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 11 8 (by omega) hder hv 12 (by omega)
  change ‖P.coeff 12‖ ≤ pairBlockEnvelope 11 8 b (11+1) at h
  rw [ten_pair_block_sum b 11 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exact first-row balance suffices for every coefficient at this degree. -/
theorem valence_11_degree_21_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (hb : 1125660*‖P.coeff 1‖+384654*‖P.coeff 2‖+31552*‖P.coeff 3‖ ≤ 76533*‖P.coeff 4‖+71170*‖P.coeff 5‖+38717*‖P.coeff 6‖+14952*‖P.coeff 7‖+4213*‖P.coeff 8‖+850*‖P.coeff 9‖+119*‖P.coeff 10‖+12*‖P.coeff 11‖)
    (n : ℕ) (hn : 11 < n) : ‖P.coeff n‖ ≤ bound 11 n P.coeff := by
  by_cases he : n = 12
  · subst n
    exact valence_11_degree_21_first_balanced P hd h0 hv hb
  have hi : 2 ≤ n-11 := by omega
  have hc : tenBadInput 11 (n-11) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-11 = j+2 := ⟨n-11-2,by omega⟩
    exact congrArg (tenBadInput 11) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 11 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any violation is in the first row and has strictly positive signed deficit. -/
theorem valence_11_degree_21_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 21)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (n : ℕ) (hn : 11 < n) (hbad : bound 11 n P.coeff < ‖P.coeff n‖) :
    n = 12 ∧ 76533*‖P.coeff 4‖+71170*‖P.coeff 5‖+38717*‖P.coeff 6‖+14952*‖P.coeff 7‖+4213*‖P.coeff 8‖+850*‖P.coeff 9‖+119*‖P.coeff 10‖+12*‖P.coeff 11‖ < 1125660*‖P.coeff 1‖+384654*‖P.coeff 2‖+31552*‖P.coeff 3‖ := by
  have he : n = 12 := by
    by_contra hne
    have hc : tenBadInput 11 (n-11) = 0 := by
      obtain ⟨j,hj⟩ : ∃ j : ℕ, n-11 = j+2 := ⟨n-11-2,by omega⟩
      exact congrArg (tenBadInput 11) hj
    obtain ⟨k,hk,hkp,_⟩ := polynomial_degree_eq_p_add_ten_counterexample_cutoff P 11
      (by omega) (by omega) h0 hv n hn hbad
    rw [hc] at hkp
    omega
  refine ⟨he,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_11_degree_21_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 5000000 in
/-- Exact signed first-row weight deficit. -/
theorem valence_12_degree_22_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (hb : 1637774*‖P.coeff 1‖+145032*‖P.coeff 2‖ ≤ 514255*‖P.coeff 3‖+602972*‖P.coeff 4‖+432251*‖P.coeff 5‖+230560*‖P.coeff 6‖+95389*‖P.coeff 7‖+30638*‖P.coeff 8‖+7479*‖P.coeff 9‖+1332*‖P.coeff 10‖+164*‖P.coeff 11‖+14*‖P.coeff 12‖) :
    ‖P.coeff 13‖ ≤ bound 12 13 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 12 8 (by omega) hder hv 13 (by omega)
  change ‖P.coeff 13‖ ≤ pairBlockEnvelope 12 8 b (12+1) at h
  rw [ten_pair_block_sum b 12 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exact first-row balance suffices for every coefficient at this degree. -/
theorem valence_12_degree_22_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (hb : 1637774*‖P.coeff 1‖+145032*‖P.coeff 2‖ ≤ 514255*‖P.coeff 3‖+602972*‖P.coeff 4‖+432251*‖P.coeff 5‖+230560*‖P.coeff 6‖+95389*‖P.coeff 7‖+30638*‖P.coeff 8‖+7479*‖P.coeff 9‖+1332*‖P.coeff 10‖+164*‖P.coeff 11‖+14*‖P.coeff 12‖)
    (n : ℕ) (hn : 12 < n) : ‖P.coeff n‖ ≤ bound 12 n P.coeff := by
  by_cases he : n = 13
  · subst n
    exact valence_12_degree_22_first_balanced P hd h0 hv hb
  have hi : 2 ≤ n-12 := by omega
  have hc : tenBadInput 12 (n-12) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-12 = j+2 := ⟨n-12-2,by omega⟩
    exact congrArg (tenBadInput 12) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 12 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any violation is in the first row and has strictly positive signed deficit. -/
theorem valence_12_degree_22_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 22)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 12 P.eval)
    (n : ℕ) (hn : 12 < n) (hbad : bound 12 n P.coeff < ‖P.coeff n‖) :
    n = 13 ∧ 514255*‖P.coeff 3‖+602972*‖P.coeff 4‖+432251*‖P.coeff 5‖+230560*‖P.coeff 6‖+95389*‖P.coeff 7‖+30638*‖P.coeff 8‖+7479*‖P.coeff 9‖+1332*‖P.coeff 10‖+164*‖P.coeff 11‖+14*‖P.coeff 12‖ < 1637774*‖P.coeff 1‖+145032*‖P.coeff 2‖ := by
  have he : n = 13 := by
    by_contra hne
    have hc : tenBadInput 12 (n-12) = 0 := by
      obtain ⟨j,hj⟩ : ∃ j : ℕ, n-12 = j+2 := ⟨n-12-2,by omega⟩
      exact congrArg (tenBadInput 12) hj
    obtain ⟨k,hk,hkp,_⟩ := polynomial_degree_eq_p_add_ten_counterexample_cutoff P 12
      (by omega) (by omega) h0 hv n hn hbad
    rw [hc] at hkp
    omega
  refine ⟨he,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_12_degree_22_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 5000000 in
/-- Exact signed first-row weight deficit. -/
theorem valence_13_degree_23_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (hb : 1400500*‖P.coeff 1‖ ≤ 1965291*‖P.coeff 2‖+3267938*‖P.coeff 3‖+3037930*‖P.coeff 4‖+2108322*‖P.coeff 5‖+1163421*‖P.coeff 6‖+518980*‖P.coeff 7‖+186699*‖P.coeff 8‖+53338*‖P.coeff 9‖+11754*‖P.coeff 10‖+1906*‖P.coeff 11‖+213*‖P.coeff 12‖+16*‖P.coeff 13‖) :
    ‖P.coeff 14‖ ≤ bound 13 14 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 13 8 (by omega) hder hv 14 (by omega)
  change ‖P.coeff 14‖ ≤ pairBlockEnvelope 13 8 b (13+1) at h
  rw [ten_pair_block_sum b 13 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [tenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exact first-row balance suffices for every coefficient at this degree. -/
theorem valence_13_degree_23_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (hb : 1400500*‖P.coeff 1‖ ≤ 1965291*‖P.coeff 2‖+3267938*‖P.coeff 3‖+3037930*‖P.coeff 4‖+2108322*‖P.coeff 5‖+1163421*‖P.coeff 6‖+518980*‖P.coeff 7‖+186699*‖P.coeff 8‖+53338*‖P.coeff 9‖+11754*‖P.coeff 10‖+1906*‖P.coeff 11‖+213*‖P.coeff 12‖+16*‖P.coeff 13‖)
    (n : ℕ) (hn : 13 < n) : ‖P.coeff n‖ ≤ bound 13 n P.coeff := by
  by_cases he : n = 14
  · subst n
    exact valence_13_degree_23_first_balanced P hd h0 hv hb
  have hi : 2 ≤ n-13 := by omega
  have hc : tenBadInput 13 (n-13) = 0 := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n-13 = j+2 := ⟨n-13-2,by omega⟩
    exact congrArg (tenBadInput 13) hj
  apply polynomial_degree_eq_p_add_ten_goodman_cutoff P 13 (by omega) (by omega) h0 hv n hn
  intro k hk hkp
  rw [hc] at hkp
  omega

/-- Any violation is in the first row and has strictly positive signed deficit. -/
theorem valence_13_degree_23_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 23)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 13 P.eval)
    (n : ℕ) (hn : 13 < n) (hbad : bound 13 n P.coeff < ‖P.coeff n‖) :
    n = 14 ∧ 1965291*‖P.coeff 2‖+3267938*‖P.coeff 3‖+3037930*‖P.coeff 4‖+2108322*‖P.coeff 5‖+1163421*‖P.coeff 6‖+518980*‖P.coeff 7‖+186699*‖P.coeff 8‖+53338*‖P.coeff 9‖+11754*‖P.coeff 10‖+1906*‖P.coeff 11‖+213*‖P.coeff 12‖+16*‖P.coeff 13‖ < 1400500*‖P.coeff 1‖ := by
  have he : n = 14 := by
    by_contra hne
    have hc : tenBadInput 13 (n-13) = 0 := by
      obtain ⟨j,hj⟩ : ∃ j : ℕ, n-13 = j+2 := ⟨n-13-2,by omega⟩
      exact congrArg (tenBadInput 13) hj
    obtain ⟨k,hk,hkp,_⟩ := polynomial_degree_eq_p_add_ten_counterexample_cutoff P 13
      (by omega) (by omega) h0 hv n hn hbad
    rw [hc] at hkp
    omega
  refine ⟨he,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_13_degree_23_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

end Goodman
end
end
