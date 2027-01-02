module

public import Goodman.Global.NineNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 8000000 in
/-- Tail weights are dominated even at the exceptional smaller valences. -/
theorem eight_pair_weight_rows_tail (p k i : ℕ) (hp : 8 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 2 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 12 ≤ p
  · exact eight_pair_weight_rows_uniform p k i h hk hkp (by omega) hi'
  have hp' : p ≤ 11 := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- All rows beyond the first tail row for the indicated range of polynomial degrees. -/
theorem polynomial_degree_le_p_add_eight_goodman_tail (P : Polynomial ℂ) (p : ℕ) (hp : 8 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+2 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+7
  · by_cases h8 : p = 8
    · subst p
      exact valence_8_degree_15_goodman_tail P (by omega) h0 hv n (by omega)
    exact polynomial_degree_le_p_add_seven_goodman P p (by omega) hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ p+8
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 6 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 6 b n at h
    have he : p+(n-p) = n := by omega
    have hs := eight_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := eight_pair_weight_rows_tail p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 8000000 in
/-- Tail weights are dominated even at the exceptional smaller valences. -/
theorem nine_pair_weight_rows_tail (p k i : ℕ) (hp : 10 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 2 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 12 ≤ p
  · exact nine_pair_weight_rows_uniform p k i h hk hkp (by omega) hi'
  have hp' : p ≤ 11 := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

/-- All rows beyond the first tail row for the indicated range of polynomial degrees. -/
theorem polynomial_degree_le_p_add_nine_goodman_tail (P : Polynomial ℂ) (p : ℕ) (hp : 10 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+2 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman_tail P p (by omega) hsmall h0 hv n hn
  by_cases hnd : n ≤ p+9
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 7 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 7 b n at h
    have he : p+(n-p) = n := by omega
    have hs := nine_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := nine_pair_weight_rows_tail p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact first-row deficit at the next uncovered degree. -/
theorem valence_8_degree_16_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 16)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 19255*‖P.coeff 1‖+5612*‖P.coeff 2‖ ≤ 60*‖P.coeff 3‖+1156*‖P.coeff 4‖+710*‖P.coeff 5‖+244*‖P.coeff 6‖+53*‖P.coeff 7‖+8*‖P.coeff 8‖)
    (n : ℕ) (hn : 8 < n) : ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases hfirst : n = 9
  · subst n
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 8 6 (by omega) hder hv 9 (by omega)
    change ‖P.coeff 9‖ ≤ pairBlockEnvelope 8 6 b (8+1) at h
    rw [eight_pair_block_sum b 8 (by omega) hb0 1 (by omega) (by omega)] at h
    norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact polynomial_degree_le_p_add_eight_goodman_tail P 8 (by omega) (by omega) h0 hv n (by omega)

/-- Strict violations at this exact degree have a first-row imbalance. -/
theorem valence_8_degree_16_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 16)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval) (n : ℕ) (hn : 8 < n)
    (hbad : bound 8 n P.coeff < ‖P.coeff n‖) :
    n = 9 ∧ 60*‖P.coeff 3‖+1156*‖P.coeff 4‖+710*‖P.coeff 5‖+244*‖P.coeff 6‖+53*‖P.coeff 7‖+8*‖P.coeff 8‖ < 19255*‖P.coeff 1‖+5612*‖P.coeff 2‖ := by
  have hrow : n = 9 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_eight_goodman_tail P 8 (by omega) (by omega) h0 hv n (by omega))) hbad
  refine ⟨hrow,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_8_degree_16_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 3000000 in
/-- Exact first-row deficit at the next uncovered degree. -/
theorem valence_9_degree_17_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 26076*‖P.coeff 1‖ ≤ 1077*‖P.coeff 2‖+10572*‖P.coeff 3‖+9376*‖P.coeff 4‖+5100*‖P.coeff 5‖+1917*‖P.coeff 6‖+498*‖P.coeff 7‖+86*‖P.coeff 8‖+10*‖P.coeff 9‖)
    (n : ℕ) (hn : 9 < n) : ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  by_cases hfirst : n = 10
  · subst n
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 9 6 (by omega) hder hv 10 (by omega)
    change ‖P.coeff 10‖ ≤ pairBlockEnvelope 9 6 b (9+1) at h
    rw [eight_pair_block_sum b 9 (by omega) hb0 1 (by omega) (by omega)] at h
    norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact polynomial_degree_le_p_add_eight_goodman_tail P 9 (by omega) (by omega) h0 hv n (by omega)

/-- Strict violations at this exact degree have a first-row imbalance. -/
theorem valence_9_degree_17_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval) (n : ℕ) (hn : 9 < n)
    (hbad : bound 9 n P.coeff < ‖P.coeff n‖) :
    n = 10 ∧ 1077*‖P.coeff 2‖+10572*‖P.coeff 3‖+9376*‖P.coeff 4‖+5100*‖P.coeff 5‖+1917*‖P.coeff 6‖+498*‖P.coeff 7‖+86*‖P.coeff 8‖+10*‖P.coeff 9‖ < 26076*‖P.coeff 1‖ := by
  have hrow : n = 10 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_eight_goodman_tail P 9 (by omega) (by omega) h0 hv n (by omega))) hbad
  refine ⟨hrow,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_9_degree_17_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 3000000 in
/-- Exact first-row deficit at the next uncovered degree. -/
theorem valence_10_degree_18_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 13384*‖P.coeff 1‖ ≤ 47568*‖P.coeff 2‖+63093*‖P.coeff 3‖+49332*‖P.coeff 4‖+27787*‖P.coeff 5‖+11712*‖P.coeff 6‖+3665*‖P.coeff 7‖+820*‖P.coeff 8‖+123*‖P.coeff 9‖+12*‖P.coeff 10‖)
    (n : ℕ) (hn : 10 < n) : ‖P.coeff n‖ ≤ bound 10 n P.coeff := by
  by_cases hfirst : n = 11
  · subst n
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 10 6 (by omega) hder hv 11 (by omega)
    change ‖P.coeff 11‖ ≤ pairBlockEnvelope 10 6 b (10+1) at h
    rw [eight_pair_block_sum b 10 (by omega) hb0 1 (by omega) (by omega)] at h
    norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact polynomial_degree_le_p_add_eight_goodman_tail P 10 (by omega) (by omega) h0 hv n (by omega)

/-- Strict violations at this exact degree have a first-row imbalance. -/
theorem valence_10_degree_18_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval) (n : ℕ) (hn : 10 < n)
    (hbad : bound 10 n P.coeff < ‖P.coeff n‖) :
    n = 11 ∧ 47568*‖P.coeff 2‖+63093*‖P.coeff 3‖+49332*‖P.coeff 4‖+27787*‖P.coeff 5‖+11712*‖P.coeff 6‖+3665*‖P.coeff 7‖+820*‖P.coeff 8‖+123*‖P.coeff 9‖+12*‖P.coeff 10‖ < 13384*‖P.coeff 1‖ := by
  have hrow : n = 11 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_eight_goodman_tail P 10 (by omega) (by omega) h0 hv n (by omega))) hbad
  refine ⟨hrow,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_10_degree_18_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 3000000 in
/-- Exact first-row deficit at the next uncovered degree. -/
theorem valence_10_degree_19_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 178718*‖P.coeff 1‖+39458*‖P.coeff 2‖ ≤ 20440*‖P.coeff 3‖+30199*‖P.coeff 4‖+20118*‖P.coeff 5‖+9059*‖P.coeff 6‖+2914*‖P.coeff 7‖+661*‖P.coeff 8‖+102*‖P.coeff 9‖+11*‖P.coeff 10‖)
    (n : ℕ) (hn : 10 < n) : ‖P.coeff n‖ ≤ bound 10 n P.coeff := by
  by_cases hfirst : n = 11
  · subst n
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 10 7 (by omega) hder hv 11 (by omega)
    change ‖P.coeff 11‖ ≤ pairBlockEnvelope 10 7 b (10+1) at h
    rw [nine_pair_block_sum b 10 (by omega) hb0 1 (by omega) (by omega)] at h
    norm_num [ninePairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact polynomial_degree_le_p_add_nine_goodman_tail P 10 (by omega) (by omega) h0 hv n (by omega)

/-- Strict violations at this exact degree have a first-row imbalance. -/
theorem valence_10_degree_19_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval) (n : ℕ) (hn : 10 < n)
    (hbad : bound 10 n P.coeff < ‖P.coeff n‖) :
    n = 11 ∧ 20440*‖P.coeff 3‖+30199*‖P.coeff 4‖+20118*‖P.coeff 5‖+9059*‖P.coeff 6‖+2914*‖P.coeff 7‖+661*‖P.coeff 8‖+102*‖P.coeff 9‖+11*‖P.coeff 10‖ < 178718*‖P.coeff 1‖+39458*‖P.coeff 2‖ := by
  have hrow : n = 11 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_nine_goodman_tail P 10 (by omega) (by omega) h0 hv n (by omega))) hbad
  refine ⟨hrow,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_10_degree_19_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

set_option maxHeartbeats 3000000 in
/-- Exact first-row deficit at the next uncovered degree. -/
theorem valence_11_degree_20_goodman_balanced_exact (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval)
    (hb : 204368*‖P.coeff 1‖ ≤ 89372*‖P.coeff 2‖+196978*‖P.coeff 3‖+178387*‖P.coeff 4‖+112393*‖P.coeff 5‖+53501*‖P.coeff 6‖+19489*‖P.coeff 7‖+5343*‖P.coeff 8‖+1059*‖P.coeff 9‖+143*‖P.coeff 10‖+13*‖P.coeff 11‖)
    (n : ℕ) (hn : 11 < n) : ‖P.coeff n‖ ≤ bound 11 n P.coeff := by
  by_cases hfirst : n = 12
  · subst n
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 11 7 (by omega) hder hv 12 (by omega)
    change ‖P.coeff 12‖ ≤ pairBlockEnvelope 11 7 b (11+1) at h
    rw [nine_pair_block_sum b 11 (by omega) hb0 1 (by omega) (by omega)] at h
    norm_num [ninePairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact polynomial_degree_le_p_add_nine_goodman_tail P 11 (by omega) (by omega) h0 hv n (by omega)

/-- Strict violations at this exact degree have a first-row imbalance. -/
theorem valence_11_degree_20_counterexample_region_exact (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval) (n : ℕ) (hn : 11 < n)
    (hbad : bound 11 n P.coeff < ‖P.coeff n‖) :
    n = 12 ∧ 89372*‖P.coeff 2‖+196978*‖P.coeff 3‖+178387*‖P.coeff 4‖+112393*‖P.coeff 5‖+53501*‖P.coeff 6‖+19489*‖P.coeff 7‖+5343*‖P.coeff 8‖+1059*‖P.coeff 9‖+143*‖P.coeff 10‖+13*‖P.coeff 11‖ < 204368*‖P.coeff 1‖ := by
  have hrow : n = 12 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_nine_goodman_tail P 11 (by omega) (by omega) h0 hv n (by omega))) hbad
  refine ⟨hrow,?_⟩
  by_contra h
  exact (not_lt_of_ge (valence_11_degree_20_goodman_balanced_exact P hd h0 hv (le_of_not_gt h) n hn)) hbad

end Goodman
end
end
