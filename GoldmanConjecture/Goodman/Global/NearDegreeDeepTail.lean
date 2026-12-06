module

public import Goodman.Global.NearDegreeTailNine

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 3000000 in
theorem seven_pair_weight_rows_tail_two (p k i : ℕ) (hp : 7 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 2 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 12 ≤ p
  · exact seven_pair_weight_rows_medium p k i h hk hkp (by omega) hi'
  have hp' : p ≤ 11 := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- Extended tail coverage, including smaller valences. -/
theorem polynomial_degree_le_p_add_seven_goodman_tail (P : Polynomial ℂ) (p : ℕ) (hp : 7 ≤ p)
    (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+2 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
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
    have hw := seven_pair_weight_rows_tail_two p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
theorem eight_pair_weight_rows_tail_three (p k i : ℕ) (hp : 7 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 3 ≤ i) (hi' : i ≤ 8) :
    eightPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 8 ≤ p
  · exact eight_pair_weight_rows_tail p k i h hk hkp (by omega) hi'
  have hp' : p = 7 := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- Extended tail coverage, including smaller valences. -/
theorem polynomial_degree_le_p_add_eight_goodman_tail_three (P : Polynomial ℂ) (p : ℕ) (hp : 7 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+3 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman_tail P p (by omega) hsmall h0 hv n (by omega)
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
    have hw := eight_pair_weight_rows_tail_three p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
theorem nine_pair_weight_rows_tail_three (p k i : ℕ) (hp : 8 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 3 ≤ i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases h : 10 ≤ p
  · exact nine_pair_weight_rows_tail p k i h hk hkp (by omega) hi'
  have hp' : p ≤ 9 := by omega
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

/-- Extended tail coverage, including smaller valences. -/
theorem polynomial_degree_le_p_add_nine_goodman_tail_three (P : Polynomial ℂ) (p : ℕ) (hp : 8 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+3 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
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
    have hw := nine_pair_weight_rows_tail_three p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- Missing first coefficient removes the sole positive first-row deficit. -/
theorem polynomial_degree_le_p_add_eight_goodman_missing_first (P : Polynomial ℂ) (p : ℕ)
    (hp : 9 ≤ p) (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 11 ≤ p
  · exact polynomial_degree_le_p_add_eight_goodman P p hlarge hd h0 hv n hn
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman P p (by omega) hsmall h0 hv n hn
  have hp' : p ≤ 10 := by omega
  interval_cases p
  · apply valence_9_degree_17_goodman_balanced_exact P (by omega) h0 hv _ n hn
    rw [h1,norm_zero,mul_zero]
    positivity
  · apply valence_10_degree_18_goodman_balanced_exact P (by omega) h0 hv _ n hn
    rw [h1,norm_zero,mul_zero]
    positivity

/-- Missing first coefficient removes the sole positive first-row deficit. -/
theorem polynomial_degree_le_p_add_nine_goodman_missing_first (P : Polynomial ℂ) (p : ℕ)
    (hp : 11 ≤ p) (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 12 ≤ p
  · exact polynomial_degree_le_p_add_nine_goodman P p hlarge hd h0 hv n hn
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman P p (by omega) hsmall h0 hv n hn
  have hp' : p ≤ 11 := by omega
  interval_cases p
  · apply valence_11_degree_20_goodman_balanced_exact P (by omega) h0 hv _ n hn
    rw [h1,norm_zero,mul_zero]
    positivity

end Goodman
end
end
