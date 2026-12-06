module

public import Goodman.Global.NearDegreeFurtherTail

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 3000000 in
/-- Exact boundary-valence comparison on surviving input indices. -/
theorem seven_pair_weight_rows_missing_three (p k i : ℕ) (hp : 6 ≤ p) (hp' : p < 7)
    (hk : 4 ≤ k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 7) :
    sevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have he : p = 6 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [sevenPairWeight,D,Nat.factorial]

/-- All coefficient inequalities under an initial zero block, including smaller valences. -/
theorem polynomial_degree_le_p_add_seven_goodman_missing_three (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 4 → P.coeff j = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 7 ≤ p
  · exact polynomial_degree_le_p_add_seven_goodman_missing_two P p hlarge hd h0 (hlow 1 (by omega) (by omega)) (hlow 2 (by omega) (by omega)) hv n hn
  by_cases hsmall : P.natDegree ≤ p+6
  · exact polynomial_degree_le_p_add_six_goodman_missing_first P p hp hsmall h0 (hlow 1 (by omega) (by omega)) hv n hn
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
    by_cases hjlow : j+1 < 4
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := seven_pair_weight_rows_missing_three p (j+1) (n-p) hp (by omega) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact boundary-valence comparison on surviving input indices. -/
theorem eight_pair_weight_rows_missing_five (p k i : ℕ) (hp : 6 ≤ p) (hp' : p < 8)
    (hk : 6 ≤ k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 8) :
    eightPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- All coefficient inequalities under an initial zero block, including smaller valences. -/
theorem polynomial_degree_le_p_add_eight_goodman_missing_five (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 6 → P.coeff j = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 8 ≤ p
  · exact polynomial_degree_le_p_add_eight_goodman_missing_two P p hlarge hd h0 (hlow 1 (by omega) (by omega)) (hlow 2 (by omega) (by omega)) hv n hn
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman_missing_three P p hp hsmall h0 (fun j hj hj' => hlow j hj (by omega)) hv n hn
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
    by_cases hjlow : j+1 < 6
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := eight_pair_weight_rows_missing_five p (j+1) (n-p) hp (by omega) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact boundary-valence comparison on surviving input indices. -/
theorem eight_pair_weight_rows_missing_four (p k i : ℕ) (hp : 7 ≤ p) (hp' : p < 8)
    (hk : 5 ≤ k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 8) :
    eightPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have he : p = 7 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [eightPairWeight,D,Nat.factorial]

/-- All coefficient inequalities under an initial zero block, including smaller valences. -/
theorem polynomial_degree_le_p_add_eight_goodman_missing_four (P : Polynomial ℂ) (p : ℕ) (hp : 7 ≤ p)
    (hd : P.natDegree ≤ p+8) (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 5 → P.coeff j = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 8 ≤ p
  · exact polynomial_degree_le_p_add_eight_goodman_missing_two P p hlarge hd h0 (hlow 1 (by omega) (by omega)) (hlow 2 (by omega) (by omega)) hv n hn
  by_cases hsmall : P.natDegree ≤ p+7
  · exact polynomial_degree_le_p_add_seven_goodman_missing_three P p (by omega) hsmall h0 (fun j hj hj' => hlow j hj (by omega)) hv n hn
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
    by_cases hjlow : j+1 < 5
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := eight_pair_weight_rows_missing_four p (j+1) (n-p) hp (by omega) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact boundary-valence comparison on surviving input indices. -/
theorem nine_pair_weight_rows_missing_five (p k i : ℕ) (hp : 6 ≤ p) (hp' : p < 10)
    (hk : 6 ≤ k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  interval_cases p <;> interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

/-- All coefficient inequalities under an initial zero block, including smaller valences. -/
theorem polynomial_degree_le_p_add_nine_goodman_missing_five (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 6 → P.coeff j = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 10 ≤ p
  · exact polynomial_degree_le_p_add_nine_goodman_missing_two P p hlarge hd h0 (hlow 1 (by omega) (by omega)) (hlow 2 (by omega) (by omega)) hv n hn
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman_missing_five P p hp hsmall h0 hlow hv n hn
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
    by_cases hjlow : j+1 < 6
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := nine_pair_weight_rows_missing_five p (j+1) (n-p) hp (by omega) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- Exact boundary-valence comparison on surviving input indices. -/
theorem nine_pair_weight_rows_missing_three (p k i : ℕ) (hp : 9 ≤ p) (hp' : p < 10)
    (hk : 4 ≤ k) (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 9) :
    ninePairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have he : p = 9 := by omega
  subst p
  interval_cases k <;> interval_cases i <;> norm_num [ninePairWeight,D,Nat.factorial]

/-- All coefficient inequalities under an initial zero block, including smaller valences. -/
theorem polynomial_degree_le_p_add_nine_goodman_missing_three (P : Polynomial ℂ) (p : ℕ) (hp : 9 ≤ p)
    (hd : P.natDegree ≤ p+9) (h0 : P.coeff 0 = 0)
    (hlow : ∀ j : ℕ, 0 < j → j < 4 → P.coeff j = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 10 ≤ p
  · exact polynomial_degree_le_p_add_nine_goodman_missing_two P p hlarge hd h0 (hlow 1 (by omega) (by omega)) (hlow 2 (by omega) (by omega)) hv n hn
  by_cases hsmall : P.natDegree ≤ p+8
  · exact polynomial_degree_le_p_add_eight_goodman_missing_two P p (by omega) hsmall h0 (hlow 1 (by omega) (by omega)) (hlow 2 (by omega) (by omega)) hv n hn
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
    by_cases hjlow : j+1 < 4
    · have hz : P.coeff (j+1) = 0 := hlow (j+1) (by omega) hjlow
      simp [b,hz]
    have hw := nine_pair_weight_rows_missing_three p (j+1) (n-p) hp (by omega) (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))


end Goodman
end
end
