module

public import Goodman.Global.NearDegreeDeepTail

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 3000000 in
/-- Finite boundary-valence extension of the existing tail weight bound. -/
theorem seven_pair_weight_rows_tail_three (p k i : ℕ) (hp : 6 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 3 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 7 ≤ p
  · exact seven_pair_weight_rows_tail_two p k i h hk hkp (by omega) hi'
  have hp' : p = 6 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- All sufficiently deep tail rows, including the additional boundary valence. -/
theorem polynomial_degree_le_p_add_seven_goodman_tail_three (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+3 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+6
  · exact polynomial_degree_le_p_add_six_goodman_tail P p (by omega) hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ p+7
  · let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 5 (by omega) hder hv n (by omega)
    change ‖P.coeff n‖ ≤ pairBlockEnvelope p 5 b n at h
    have he : p+(n-p) = n := by omega
    have hs := seven_pair_block_sum b p (by omega) hb (n-p) (by omega) (by omega)
    rw [he] at hs
    apply h.trans
    rw [hs]
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hw := seven_pair_weight_rows_tail_three p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Finite boundary-valence extension of the existing tail weight bound. -/
theorem eight_pair_weight_rows_tail_four (p k i : ℕ) (hp : 6 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 4 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 7 ≤ p
  · exact eight_pair_weight_rows_tail_three p k i h hk hkp (by omega) hi'
  have hp' : p = 6 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- All sufficiently deep tail rows, including the additional boundary valence. -/
theorem polynomial_degree_le_p_add_eight_goodman_tail_four (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+4 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman_tail_three P p (by omega) hsmall h0 hv n (by omega)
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
    have hw := eight_pair_weight_rows_tail_four p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Finite boundary-valence extension of the existing tail weight bound. -/
theorem nine_pair_weight_rows_tail_four (p k i : ℕ) (hp : 7 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 4 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 8 ≤ p
  · exact nine_pair_weight_rows_tail_three p k i h hk hkp (by omega) hi'
  have hp' : p = 7 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

/-- All sufficiently deep tail rows, including the additional boundary valence. -/
theorem polynomial_degree_le_p_add_nine_goodman_tail_four (P : Polynomial ℂ) (p : ℕ) (hp : 7 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+4 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman_tail_three P p (by omega) hsmall h0 hv n (by omega)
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
    have hw := nine_pair_weight_rows_tail_four p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Finite boundary-valence extension of the existing tail weight bound. -/
theorem nine_pair_weight_rows_tail_five (p k i : ℕ) (hp : 6 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 5 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 7 ≤ p
  · exact nine_pair_weight_rows_tail_four p k i h hk hkp (by omega) hi'
  have hp' : p = 6 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

/-- All sufficiently deep tail rows, including the additional boundary valence. -/
theorem polynomial_degree_le_p_add_nine_goodman_tail_five (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+5 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman_tail_four P p (by omega) hsmall h0 hv n (by omega)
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
    have hw := nine_pair_weight_rows_tail_five p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- The first row is dominated on all surviving input indices. -/
theorem seven_pair_weight_first_missing_two (p k : ℕ) (hp : 7 ≤ p) (hk : 3 ≤ k)
    (hkp : k ≤ p) (hp' : p ≤ 8) :
    sevenPairWeight ((p : ℝ)+1-k) 1 ≤ D p k (p+1) := by
  interval_cases p <;> interval_cases k <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- At valence seven and eight, vanishing first two coefficients eliminate all seven-factor deficits. -/
theorem polynomial_degree_le_p_add_seven_goodman_missing_two (P : Polynomial ℂ) (p : ℕ)
    (hp : 7 ≤ p) (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = 0) (h2 : P.coeff 2 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 9 ≤ p
  · exact polynomial_degree_le_p_add_seven_goodman P p hlarge hd h0 hv n hn
  by_cases hsmall : P.natDegree ≤ p+6
  · exact polynomial_degree_le_p_add_six_goodman_missing_first P p (by omega) hsmall h0 h1 hv n hn
  by_cases hfirst : n = p+1
  · subst n
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb : b 0 = 0 := by simp [b,h0]
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P p 5 (by omega) hder hv (p+1) (by omega)
    change ‖P.coeff (p+1)‖ ≤ pairBlockEnvelope p 5 b (p+1) at h
    rw [seven_pair_block_sum b p (by omega) hb 1 (by omega) (by omega)] at h
    apply h.trans
    unfold bound
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    by_cases hj1 : j+1 = 1
    · simp [b,hj1,h1]
    by_cases hj2 : j+1 = 2
    · simp [b,hj2,h2]
    have hw := seven_pair_weight_first_missing_two p (j+1) hp (by omega) hjp (by omega)
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  exact polynomial_degree_le_p_add_seven_goodman_tail P p hp hd h0 hv n (by omega)

/-- Extend the eight-factor all-row result under two missing initial coefficients. -/
theorem polynomial_degree_le_p_add_eight_goodman_missing_two (P : Polynomial ℂ) (p : ℕ)
    (hp : 8 ≤ p) (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = 0) (h2 : P.coeff 2 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 9 ≤ p
  · exact polynomial_degree_le_p_add_eight_goodman_missing_first P p hlarge hd h0 h1 hv n hn
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman_missing_two P p (by omega) hsmall h0 h1 h2 hv n hn
  have hp' : p = 8 := by omega
  subst p
  apply valence_8_degree_16_goodman_balanced_exact P (by omega) h0 hv _ n hn
  simp only [h1,h2,norm_zero,mul_zero,add_zero]
  positivity

/-- Extend the nine-factor all-row result under two missing initial coefficients. -/
theorem polynomial_degree_le_p_add_nine_goodman_missing_two (P : Polynomial ℂ) (p : ℕ)
    (hp : 10 ≤ p) (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = 0) (h2 : P.coeff 2 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 11 ≤ p
  · exact polynomial_degree_le_p_add_nine_goodman_missing_first P p hlarge hd h0 h1 hv n hn
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman_missing_two P p (by omega) hsmall h0 h1 h2 hv n hn
  have hp' : p = 10 := by omega
  subst p
  apply valence_10_degree_19_goodman_balanced_exact P (by omega) h0 hv _ n hn
  simp only [h1,h2,norm_zero,mul_zero,add_zero]
  positivity

end Goodman
end
end
