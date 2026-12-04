module

public import Goodman.Global.FiveNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- At valence four, the five-exterior envelope proves all rows after the first. -/
theorem quadrivalent_nine_goodman_tail (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval) (n : ℕ) (hn : 6 ≤ n) :
    ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases hnd : n ≤ 9
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 4 3 (by omega) hder hv n (by omega)
    interval_cases n <;>
      norm_num [pairBlockEnvelope,pairBlockBase,jetRestore,jetPrefix,hornerMoment,hornerMass,h0] at h <;>
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] <;>
      linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3),norm_nonneg (P.coeff 4)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 4 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- At valence five, the five-exterior envelope proves all rows after the first. -/
theorem pentavalent_ten_goodman_tail (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval) (n : ℕ) (hn : 7 ≤ n) :
    ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hnd : n ≤ 10
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 5 3 (by omega) hder hv n (by omega)
    interval_cases n <;>
      norm_num [pairBlockEnvelope,pairBlockBase,jetRestore,jetPrefix,hornerMoment,hornerMass,h0] at h <;>
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] <;>
      linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3),norm_nonneg (P.coeff 4),norm_nonneg (P.coeff 5)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 5 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- All rows except possibly the first for arbitrary valence p≥4 and degree p+5. -/
theorem polynomial_degree_le_p_add_five_goodman_tail (P : Polynomial ℂ) (p : ℕ) (hp : 4 ≤ p)
    (hd : P.natDegree ≤ p+5) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+2 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+4
  · exact polynomial_degree_le_p_add_four_goodman P p hp hsmall h0 hv n (by omega)
  by_cases hp4 : p = 4
  · subst p
    exact quadrivalent_nine_goodman_tail P (by omega) h0 hv n (by omega)
  by_cases hp5 : p = 5
  · subst p
    exact pentavalent_ten_goodman_tail P (by omega) h0 hv n (by omega)
  exact polynomial_degree_le_p_add_five_goodman P p (by omega) hd h0 hv n (by omega)

/-- Exact first-row deficit for p=4. A balanced initial jet closes the remaining row. -/
theorem quadrivalent_nine_goodman_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 64*‖P.coeff 1‖+5*‖P.coeff 2‖ ≤ 6*‖P.coeff 3‖+3*‖P.coeff 4‖) :
    ‖P.coeff 5‖ ≤ bound 4 5 P.coeff := by
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 4 3 (by omega) hder hv 5 (by omega)
  norm_num [pairBlockEnvelope,pairBlockBase,jetRestore,jetPrefix,hornerMoment,hornerMass,h0] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Exact first-row deficit for p=5. A balanced initial jet closes the remaining row. -/
theorem pentavalent_ten_goodman_first_balanced (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 54*‖P.coeff 1‖ ≤ 59*‖P.coeff 2‖+57*‖P.coeff 3‖+23*‖P.coeff 4‖+5*‖P.coeff 5‖) :
    ‖P.coeff 6‖ ≤ bound 5 6 P.coeff := by
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 3 (by omega) hder hv 6 (by omega)
  norm_num [pairBlockEnvelope,pairBlockBase,jetRestore,jetPrefix,hornerMoment,hornerMass,h0] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The degree-nine quadrivalent class with a balanced jet satisfies all rows. -/
theorem quadrivalent_nine_goodman_balanced (P : Polynomial ℂ) (hd : P.natDegree ≤ 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 64*‖P.coeff 1‖+5*‖P.coeff 2‖ ≤ 6*‖P.coeff 3‖+3*‖P.coeff 4‖)
    (n : ℕ) (hn : 4 < n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 8
  · exact polynomial_degree_le_p_add_four_goodman P 4 (by omega) hsmall h0 hv n hn
  by_cases hfirst : n = 5
  · subst n
    exact quadrivalent_nine_goodman_first_balanced P (by omega) h0 hv hb
  exact quadrivalent_nine_goodman_tail P (by omega) h0 hv n (by omega)

/-- The degree-ten pentavalent class with a balanced jet satisfies all rows. -/
theorem pentavalent_ten_goodman_balanced (P : Polynomial ℂ) (hd : P.natDegree ≤ 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 54*‖P.coeff 1‖ ≤ 59*‖P.coeff 2‖+57*‖P.coeff 3‖+23*‖P.coeff 4‖+5*‖P.coeff 5‖)
    (n : ℕ) (hn : 5 < n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 9
  · exact polynomial_degree_le_p_add_four_goodman P 5 (by omega) hsmall h0 hv n hn
  by_cases hfirst : n = 6
  · subst n
    exact pentavalent_ten_goodman_first_balanced P (by omega) h0 hv hb
  exact pentavalent_ten_goodman_tail P (by omega) h0 hv n (by omega)

set_option maxHeartbeats 3000000 in
/-- Six-exterior-factor envelope, exact finite weight domination for valence 6. -/
theorem valence_6_degree_12_goodman_tail (P : Polynomial ℂ) (hd : P.natDegree ≤ 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval) (n : ℕ) (hn : 8 ≤ n) :
    ‖P.coeff n‖ ≤ bound 6 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 11
  · exact polynomial_degree_le_p_add_five_goodman P 6 (by omega) hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ 12
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 6 4 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 6 4 b n at h
    have hs := six_pair_block_sum b 6 (by omega) hb0 (n-6) (by omega) (by omega)
    rw [show 6+(n-6) = n by omega] at hs
    rw [hs] at h
    interval_cases n <;>
      norm_num [sixPairWeight,Finset.sum_range_succ,b] at h <;>
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] <;>
      linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3),norm_nonneg (P.coeff 4),norm_nonneg (P.coeff 5),norm_nonneg (P.coeff 6)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 6 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- The exact first-row deficit is absorbed by the indicated initial-jet balance. -/
theorem valence_6_degree_12_goodman_balanced (P : Polynomial ℂ) (hd : P.natDegree ≤ 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval)
    (hb : 473*‖P.coeff 1‖ ≤ 72*‖P.coeff 2‖+181*‖P.coeff 3‖+104*‖P.coeff 4‖+32*‖P.coeff 5‖+6*‖P.coeff 6‖)
    (n : ℕ) (hn : 6 < n) : ‖P.coeff n‖ ≤ bound 6 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 11
  · exact polynomial_degree_le_p_add_five_goodman P 6 (by omega) hsmall h0 hv n hn
  by_cases hfirst : n = 7
  · subst n
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 6 4 (by omega) hder hv 7 (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    change ‖P.coeff 7‖ ≤ pairBlockEnvelope 6 4 b 7 at h
    have hs := six_pair_block_sum b 6 (by omega) hb0 1 (by omega) (by omega)
    change pairBlockEnvelope 6 4 b 7 = _ at hs
    rw [hs] at h
    norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact valence_6_degree_12_goodman_tail P hd h0 hv n (by omega)

set_option maxHeartbeats 3000000 in
/-- Six-exterior-factor envelope, exact finite weight domination for valence 7. -/
theorem valence_7_degree_13_goodman_tail (P : Polynomial ℂ) (hd : P.natDegree ≤ 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval) (n : ℕ) (hn : 9 ≤ n) :
    ‖P.coeff n‖ ≤ bound 7 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 12
  · exact polynomial_degree_le_p_add_five_goodman P 7 (by omega) hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ 13
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 7 4 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 7 4 b n at h
    have hs := six_pair_block_sum b 7 (by omega) hb0 (n-7) (by omega) (by omega)
    rw [show 7+(n-7) = n by omega] at hs
    rw [hs] at h
    interval_cases n <;>
      norm_num [sixPairWeight,Finset.sum_range_succ,b] at h <;>
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] <;>
      linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3),norm_nonneg (P.coeff 4),norm_nonneg (P.coeff 5),norm_nonneg (P.coeff 6),norm_nonneg (P.coeff 7)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 7 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 3000000 in
/-- The exact first-row deficit is absorbed by the indicated initial-jet balance. -/
theorem valence_7_degree_13_goodman_balanced (P : Polynomial ℂ) (hd : P.natDegree ≤ 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 74*‖P.coeff 1‖ ≤ 1100*‖P.coeff 2‖+1138*‖P.coeff 3‖+662*‖P.coeff 4‖+246*‖P.coeff 5‖+57*‖P.coeff 6‖+8*‖P.coeff 7‖)
    (n : ℕ) (hn : 7 < n) : ‖P.coeff n‖ ≤ bound 7 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 12
  · exact polynomial_degree_le_p_add_five_goodman P 7 (by omega) hsmall h0 hv n hn
  by_cases hfirst : n = 8
  · subst n
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 7 4 (by omega) hder hv 8 (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    change ‖P.coeff 8‖ ≤ pairBlockEnvelope 7 4 b 8 at h
    have hs := six_pair_block_sum b 7 (by omega) hb0 1 (by omega) (by omega)
    change pairBlockEnvelope 7 4 b 8 = _ at hs
    rw [hs] at h
    norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact valence_7_degree_13_goodman_tail P hd h0 hv n (by omega)

set_option maxHeartbeats 3000000 in
/-- Six-exterior-factor envelope, exact finite weight domination for valence 8. -/
theorem valence_8_degree_14_goodman_all (P : Polynomial ℂ) (hd : P.natDegree ≤ 14)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval) (n : ℕ) (hn : 9 ≤ n) :
    ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 13
  · exact polynomial_degree_le_p_add_five_goodman P 8 (by omega) hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ 14
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 8 4 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 8 4 b n at h
    have hs := six_pair_block_sum b 8 (by omega) hb0 (n-8) (by omega) (by omega)
    rw [show 8+(n-8) = n by omega] at hs
    rw [hs] at h
    interval_cases n <;>
      norm_num [sixPairWeight,Finset.sum_range_succ,b] at h <;>
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] <;>
      linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3),norm_nonneg (P.coeff 4),norm_nonneg (P.coeff 5),norm_nonneg (P.coeff 6),norm_nonneg (P.coeff 7),norm_nonneg (P.coeff 8)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 8 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- A strict violation in this degree range must lie in the unbalanced first row. -/
theorem valence_4_degree_9_counterexample_region (P : Polynomial ℂ) (hd : P.natDegree ≤ 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval) (n : ℕ) (hn : 4 < n)
    (hbad : bound 4 n P.coeff < ‖P.coeff n‖) :
    P.natDegree = 9 ∧ n = 5 ∧ 6*‖P.coeff 3‖+3*‖P.coeff 4‖ < 64*‖P.coeff 1‖+5*‖P.coeff 2‖ := by
  have hdegree : P.natDegree = 9 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_four_goodman P 4 (by omega) (by omega) h0 hv n hn)) hbad
  have hrow : n = 5 := by
    by_contra h
    exact (not_lt_of_ge (quadrivalent_nine_goodman_tail P hdegree h0 hv n (by omega))) hbad
  refine ⟨hdegree,hrow,?_⟩
  by_cases hb : 64*‖P.coeff 1‖+5*‖P.coeff 2‖ ≤ 6*‖P.coeff 3‖+3*‖P.coeff 4‖
  · exact False.elim ((not_lt_of_ge (quadrivalent_nine_goodman_balanced P hd h0 hv hb n hn)) hbad)
  · exact lt_of_not_ge hb

/-- A strict violation in this degree range must lie in the unbalanced first row. -/
theorem valence_5_degree_10_counterexample_region (P : Polynomial ℂ) (hd : P.natDegree ≤ 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval) (n : ℕ) (hn : 5 < n)
    (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    P.natDegree = 10 ∧ n = 6 ∧ 59*‖P.coeff 2‖+57*‖P.coeff 3‖+23*‖P.coeff 4‖+5*‖P.coeff 5‖ < 54*‖P.coeff 1‖ := by
  have hdegree : P.natDegree = 10 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_four_goodman P 5 (by omega) (by omega) h0 hv n hn)) hbad
  have hrow : n = 6 := by
    by_contra h
    exact (not_lt_of_ge (pentavalent_ten_goodman_tail P hdegree h0 hv n (by omega))) hbad
  refine ⟨hdegree,hrow,?_⟩
  by_cases hb : 54*‖P.coeff 1‖ ≤ 59*‖P.coeff 2‖+57*‖P.coeff 3‖+23*‖P.coeff 4‖+5*‖P.coeff 5‖
  · exact False.elim ((not_lt_of_ge (pentavalent_ten_goodman_balanced P hd h0 hv hb n hn)) hbad)
  · exact lt_of_not_ge hb

set_option maxHeartbeats 6000000 in
/-- Exact 6-exterior-factor envelope at valence 9; certified rows begin at 10. -/
theorem valence_9_degree_15_goodman_all (P : Polynomial ℂ) (hd : P.natDegree ≤ 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval) (n : ℕ) (hn : 10 ≤ n) :
    ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 14
  · exact polynomial_degree_le_p_add_five_goodman P 9 (by omega) hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ 15
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 9 4 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : b 0 = 0 := by simp [b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 9 4 b n at h
    have hs := six_pair_block_sum b 9 (by omega) hb0 (n-9) (by omega) (by omega)
    rw [show 9+(n-9) = n by omega] at hs
    rw [hs] at h
    interval_cases n <;>
      norm_num [sixPairWeight,Finset.sum_range_succ,b] at h <;>
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] <;>
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 9 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 6000000 in
/-- Exact 7-exterior-factor envelope at valence 9; certified rows begin at 10. -/
theorem valence_9_degree_16_goodman_all (P : Polynomial ℂ) (hd : P.natDegree ≤ 16)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval) (n : ℕ) (hn : 10 ≤ n) :
    ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 15
  · exact valence_9_degree_15_goodman_all P hsmall h0 hv n hn
  by_cases hnd : n ≤ 16
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 9 5 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : jetPrefix b 0 = 0 := by norm_num [jetPrefix,b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 9 5 b n at h
    interval_cases n
    · change ‖P.coeff 10‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 9 + pairBlockEnvelope 9 4 (jetPrefix b) 10 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 10 = _ at hs1
      rw [hs1] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    · change ‖P.coeff 11‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 10 + pairBlockEnvelope 9 4 (jetPrefix b) 11 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 10 = _ at hs1
      rw [hs1] at h
      have hs2 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 11 = _ at hs2
      rw [hs2] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    · change ‖P.coeff 12‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 11 + pairBlockEnvelope 9 4 (jetPrefix b) 12 at h
      have hs2 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 11 = _ at hs2
      rw [hs2] at h
      have hs3 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 12 = _ at hs3
      rw [hs3] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    · change ‖P.coeff 13‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 12 + pairBlockEnvelope 9 4 (jetPrefix b) 13 at h
      have hs3 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 12 = _ at hs3
      rw [hs3] at h
      have hs4 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 13 = _ at hs4
      rw [hs4] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    · change ‖P.coeff 14‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 13 + pairBlockEnvelope 9 4 (jetPrefix b) 14 at h
      have hs4 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 13 = _ at hs4
      rw [hs4] at h
      have hs5 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 14 = _ at hs5
      rw [hs5] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    · change ‖P.coeff 15‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 14 + pairBlockEnvelope 9 4 (jetPrefix b) 15 at h
      have hs5 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 14 = _ at hs5
      rw [hs5] at h
      have hs6 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 15 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
    · change ‖P.coeff 16‖ ≤ pairBlockEnvelope 9 4 (jetPrefix b) 15 + pairBlockEnvelope 9 4 (jetPrefix b) 16 at h
      have hs6 := six_pair_block_sum (jetPrefix b) 9 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 9 4 (jetPrefix b) 15 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 9 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 6000000 in
/-- Exact 7-exterior-factor envelope at valence 8; certified rows begin at 10. -/
theorem valence_8_degree_15_goodman_tail (P : Polynomial ℂ) (hd : P.natDegree ≤ 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval) (n : ℕ) (hn : 10 ≤ n) :
    ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 14
  · exact valence_8_degree_14_goodman_all P hsmall h0 hv n (by omega)
  by_cases hnd : n ≤ 15
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 8 5 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : jetPrefix b 0 = 0 := by norm_num [jetPrefix,b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 8 5 b n at h
    interval_cases n
    · change ‖P.coeff 10‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 9 + pairBlockEnvelope 8 4 (jetPrefix b) 10 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 9 = _ at hs1
      rw [hs1] at h
      have hs2 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 10 = _ at hs2
      rw [hs2] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    · change ‖P.coeff 11‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 10 + pairBlockEnvelope 8 4 (jetPrefix b) 11 at h
      have hs2 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 10 = _ at hs2
      rw [hs2] at h
      have hs3 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 11 = _ at hs3
      rw [hs3] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    · change ‖P.coeff 12‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 11 + pairBlockEnvelope 8 4 (jetPrefix b) 12 at h
      have hs3 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 11 = _ at hs3
      rw [hs3] at h
      have hs4 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 12 = _ at hs4
      rw [hs4] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    · change ‖P.coeff 13‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 12 + pairBlockEnvelope 8 4 (jetPrefix b) 13 at h
      have hs4 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 12 = _ at hs4
      rw [hs4] at h
      have hs5 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 13 = _ at hs5
      rw [hs5] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    · change ‖P.coeff 14‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 13 + pairBlockEnvelope 8 4 (jetPrefix b) 14 at h
      have hs5 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 13 = _ at hs5
      rw [hs5] at h
      have hs6 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 14 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
    · change ‖P.coeff 15‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 14 + pairBlockEnvelope 8 4 (jetPrefix b) 15 at h
      have hs6 := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 8 4 (jetPrefix b) 14 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 8 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 6000000 in
/-- Absorb the only positive seven-factor first-row deficit at valence eight. -/
theorem valence_8_degree_15_goodman_balanced (P : Polynomial ℂ) (hd : P.natDegree ≤ 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 3041*‖P.coeff 1‖ ≤ 2486*‖P.coeff 2‖+3714*‖P.coeff 3‖+2596*‖P.coeff 4‖+1180*‖P.coeff 5‖+360*‖P.coeff 6‖+71*‖P.coeff 7‖+9*‖P.coeff 8‖)
    (n : ℕ) (hn : 8 < n) : ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 14
  · exact valence_8_degree_14_goodman_all P hsmall h0 hv n (by omega)
  by_cases hfirst : n = 9
  · subst n
    have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 8 5 (by omega) hder hv 9 (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : jetPrefix b 0 = 0 := by norm_num [jetPrefix,b,h0]
    change ‖P.coeff 9‖ ≤ pairBlockEnvelope 8 4 (jetPrefix b) 8 + pairBlockEnvelope 8 4 (jetPrefix b) 9 at h
    have hs := six_pair_block_sum (jetPrefix b) 8 (by omega) hb0 1 (by omega) (by omega)
    change pairBlockEnvelope 8 4 (jetPrefix b) 9 = _ at hs
    rw [hs] at h
    norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    linarith only [h,hb]
  exact valence_8_degree_15_goodman_tail P hd h0 hv n (by omega)

/-- A strict violation in the newly covered degree range is confined to the first row. -/
theorem valence_6_degree_12_counterexample_region (P : Polynomial ℂ) (hd : P.natDegree ≤ 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval) (n : ℕ) (hn : 6 < n)
    (hbad : bound 6 n P.coeff < ‖P.coeff n‖) :
    P.natDegree = 12 ∧ n = 7 ∧ 72*‖P.coeff 2‖+181*‖P.coeff 3‖+104*‖P.coeff 4‖+32*‖P.coeff 5‖+6*‖P.coeff 6‖ < 473*‖P.coeff 1‖ := by
  have hdegree : P.natDegree = 12 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_five_goodman P 6 (by omega) (by omega) h0 hv n hn)) hbad
  have hrow : n = 7 := by
    by_contra h
    exact (not_lt_of_ge (valence_6_degree_12_goodman_tail P hd h0 hv n (by omega))) hbad
  refine ⟨hdegree,hrow,?_⟩
  by_cases hb : 473*‖P.coeff 1‖ ≤ 72*‖P.coeff 2‖+181*‖P.coeff 3‖+104*‖P.coeff 4‖+32*‖P.coeff 5‖+6*‖P.coeff 6‖
  · exact False.elim ((not_lt_of_ge (valence_6_degree_12_goodman_balanced P hd h0 hv hb n hn)) hbad)
  · exact lt_of_not_ge hb

/-- A strict violation in the newly covered degree range is confined to the first row. -/
theorem valence_7_degree_13_counterexample_region (P : Polynomial ℂ) (hd : P.natDegree ≤ 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval) (n : ℕ) (hn : 7 < n)
    (hbad : bound 7 n P.coeff < ‖P.coeff n‖) :
    P.natDegree = 13 ∧ n = 8 ∧ 1100*‖P.coeff 2‖+1138*‖P.coeff 3‖+662*‖P.coeff 4‖+246*‖P.coeff 5‖+57*‖P.coeff 6‖+8*‖P.coeff 7‖ < 74*‖P.coeff 1‖ := by
  have hdegree : P.natDegree = 13 := by
    by_contra h
    exact (not_lt_of_ge (polynomial_degree_le_p_add_five_goodman P 7 (by omega) (by omega) h0 hv n hn)) hbad
  have hrow : n = 8 := by
    by_contra h
    exact (not_lt_of_ge (valence_7_degree_13_goodman_tail P hd h0 hv n (by omega))) hbad
  refine ⟨hdegree,hrow,?_⟩
  by_cases hb : 74*‖P.coeff 1‖ ≤ 1100*‖P.coeff 2‖+1138*‖P.coeff 3‖+662*‖P.coeff 4‖+246*‖P.coeff 5‖+57*‖P.coeff 6‖+8*‖P.coeff 7‖
  · exact False.elim ((not_lt_of_ge (valence_7_degree_13_goodman_balanced P hd h0 hv hb n hn)) hbad)
  · exact lt_of_not_ge hb

/-- A strict violation in the newly covered degree range is confined to the first row. -/
theorem valence_8_degree_15_counterexample_region (P : Polynomial ℂ) (hd : P.natDegree ≤ 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval) (n : ℕ) (hn : 8 < n)
    (hbad : bound 8 n P.coeff < ‖P.coeff n‖) :
    P.natDegree = 15 ∧ n = 9 ∧ 2486*‖P.coeff 2‖+3714*‖P.coeff 3‖+2596*‖P.coeff 4‖+1180*‖P.coeff 5‖+360*‖P.coeff 6‖+71*‖P.coeff 7‖+9*‖P.coeff 8‖ < 3041*‖P.coeff 1‖ := by
  have hdegree : P.natDegree = 15 := by
    by_contra h
    exact (not_lt_of_ge (valence_8_degree_14_goodman_all P (by omega) h0 hv n (by omega))) hbad
  have hrow : n = 9 := by
    by_contra h
    exact (not_lt_of_ge (valence_8_degree_15_goodman_tail P hd h0 hv n (by omega))) hbad
  refine ⟨hdegree,hrow,?_⟩
  by_cases hb : 3041*‖P.coeff 1‖ ≤ 2486*‖P.coeff 2‖+3714*‖P.coeff 3‖+2596*‖P.coeff 4‖+1180*‖P.coeff 5‖+360*‖P.coeff 6‖+71*‖P.coeff 7‖+9*‖P.coeff 8‖
  · exact False.elim ((not_lt_of_ge (valence_8_degree_15_goodman_balanced P hd h0 hv hb n hn)) hbad)
  · exact lt_of_not_ge hb

/-- All rows for every valence at least eight and degree at most p+6. -/
theorem polynomial_degree_le_p_add_six_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 8 ≤ p)
    (hd : P.natDegree ≤ p+6) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h8 : p = 8
  · subst p
    exact valence_8_degree_14_goodman_all P (by omega) h0 hv n (by omega)
  by_cases h9 : p = 9
  · subst p
    exact valence_9_degree_15_goodman_all P (by omega) h0 hv n (by omega)
  exact polynomial_degree_le_p_add_six_goodman_large P p (by omega) hd h0 hv n hn

/-- Any polynomial violation at valence at least eight requires seven extra degrees. -/
theorem polynomial_counterexample_degree_seven_lower (P : Polynomial ℂ) (p n : ℕ) (hp : 8 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+7 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_six_goodman P p hp (by omega) h0 hv n hn)) hbad

/-- Six-extra-degree tail theorem, including the two exceptional low valences. -/
theorem polynomial_degree_le_p_add_six_goodman_tail (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+6) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p+2 ≤ n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h6 : p = 6
  · subst p
    exact valence_6_degree_12_goodman_tail P (by omega) h0 hv n (by omega)
  by_cases h7 : p = 7
  · subst p
    exact valence_7_degree_13_goodman_tail P (by omega) h0 hv n (by omega)
  exact polynomial_degree_le_p_add_six_goodman P p (by omega) hd h0 hv n (by omega)

/-- With the first coefficient absent, six extra degrees are covered at every p≥6. -/
theorem polynomial_degree_le_p_add_six_goodman_missing_first (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+6) (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h6 : p = 6
  · subst p
    apply valence_6_degree_12_goodman_balanced P (by omega) h0 hv _ n hn
    rw [h1,norm_zero,mul_zero]
    positivity
  by_cases h7 : p = 7
  · subst p
    apply valence_7_degree_13_goodman_balanced P (by omega) h0 hv _ n hn
    rw [h1,norm_zero,mul_zero]
    positivity
  exact polynomial_degree_le_p_add_six_goodman P p (by omega) hd h0 hv n hn

end Goodman
end
end
