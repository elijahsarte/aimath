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


set_option maxHeartbeats 6000000 in
/-- Every Goodman row through degree 17 at valence 10. -/
theorem valence_10_degree_17_goodman_all (P : Polynomial ℂ) (hd : P.natDegree ≤ 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval) (n : ℕ) (hn : 11 ≤ n) :
    ‖P.coeff n‖ ≤ bound 10 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 16
  · exact polynomial_degree_le_p_add_six_goodman P 10 (by omega) (by omega) h0 hv n (by omega)
  by_cases hnd : n ≤ 17
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 10 5 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : jetPrefix b 0 = 0 := by norm_num [jetPrefix,b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 10 5 b n at h
    interval_cases n
    · change ‖P.coeff 11‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 10 + pairBlockEnvelope 10 4 (jetPrefix b) 11 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 11 = _ at hs1
      rw [hs1] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    · change ‖P.coeff 12‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 11 + pairBlockEnvelope 10 4 (jetPrefix b) 12 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 11 = _ at hs1
      rw [hs1] at h
      have hs2 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 12 = _ at hs2
      rw [hs2] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    · change ‖P.coeff 13‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 12 + pairBlockEnvelope 10 4 (jetPrefix b) 13 at h
      have hs2 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 12 = _ at hs2
      rw [hs2] at h
      have hs3 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 13 = _ at hs3
      rw [hs3] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    · change ‖P.coeff 14‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 13 + pairBlockEnvelope 10 4 (jetPrefix b) 14 at h
      have hs3 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 13 = _ at hs3
      rw [hs3] at h
      have hs4 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 14 = _ at hs4
      rw [hs4] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    · change ‖P.coeff 15‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 14 + pairBlockEnvelope 10 4 (jetPrefix b) 15 at h
      have hs4 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 14 = _ at hs4
      rw [hs4] at h
      have hs5 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 15 = _ at hs5
      rw [hs5] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    · change ‖P.coeff 16‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 15 + pairBlockEnvelope 10 4 (jetPrefix b) 16 at h
      have hs5 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 15 = _ at hs5
      rw [hs5] at h
      have hs6 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 16 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
    · change ‖P.coeff 17‖ ≤ pairBlockEnvelope 10 4 (jetPrefix b) 16 + pairBlockEnvelope 10 4 (jetPrefix b) 17 at h
      have hs6 := six_pair_block_sum (jetPrefix b) 10 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 10 4 (jetPrefix b) 16 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 10 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 6000000 in
/-- Every Goodman row through degree 18 at valence 11. -/
theorem valence_11_degree_18_goodman_all (P : Polynomial ℂ) (hd : P.natDegree ≤ 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval) (n : ℕ) (hn : 12 ≤ n) :
    ‖P.coeff n‖ ≤ bound 11 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 17
  · exact polynomial_degree_le_p_add_six_goodman P 11 (by omega) (by omega) h0 hv n (by omega)
  by_cases hnd : n ≤ 18
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 11 5 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : jetPrefix b 0 = 0 := by norm_num [jetPrefix,b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 11 5 b n at h
    interval_cases n
    · change ‖P.coeff 12‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 11 + pairBlockEnvelope 11 4 (jetPrefix b) 12 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 12 = _ at hs1
      rw [hs1] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 13‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 12 + pairBlockEnvelope 11 4 (jetPrefix b) 13 at h
      have hs1 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 12 = _ at hs1
      rw [hs1] at h
      have hs2 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 13 = _ at hs2
      rw [hs2] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 14‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 13 + pairBlockEnvelope 11 4 (jetPrefix b) 14 at h
      have hs2 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 13 = _ at hs2
      rw [hs2] at h
      have hs3 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 14 = _ at hs3
      rw [hs3] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 15‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 14 + pairBlockEnvelope 11 4 (jetPrefix b) 15 at h
      have hs3 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 14 = _ at hs3
      rw [hs3] at h
      have hs4 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 15 = _ at hs4
      rw [hs4] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 16‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 15 + pairBlockEnvelope 11 4 (jetPrefix b) 16 at h
      have hs4 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 15 = _ at hs4
      rw [hs4] at h
      have hs5 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 16 = _ at hs5
      rw [hs5] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 17‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 16 + pairBlockEnvelope 11 4 (jetPrefix b) 17 at h
      have hs5 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 16 = _ at hs5
      rw [hs5] at h
      have hs6 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 17 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 18‖ ≤ pairBlockEnvelope 11 4 (jetPrefix b) 17 + pairBlockEnvelope 11 4 (jetPrefix b) 18 at h
      have hs6 := six_pair_block_sum (jetPrefix b) 11 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix b) 17 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 11 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

set_option maxHeartbeats 6000000 in
/-- All eight-exterior-factor rows at valence eleven, using a two-stage split. -/
theorem valence_11_degree_19_goodman_all (P : Polynomial ℂ) (hd : P.natDegree ≤ 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 11 P.eval) (n : ℕ) (hn : 12 ≤ n) :
    ‖P.coeff n‖ ≤ bound 11 n P.coeff := by
  by_cases hsmall : P.natDegree ≤ 18
  · exact valence_11_degree_18_goodman_all P hsmall h0 hv n hn
  by_cases hnd : n ≤ 19
  · have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
    have h := polynomial_pair_block_envelope P 11 6 (by omega) hder hv n (by omega)
    let b : ℕ → ℝ := fun j => ‖P.coeff j‖
    have hb0 : jetPrefix (jetPrefix b) 0 = 0 := by norm_num [jetPrefix,b,h0]
    change ‖P.coeff n‖ ≤ pairBlockEnvelope 11 6 b n at h
    interval_cases n
    · change ‖P.coeff 12‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 10 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 11) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 11 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12) at h
      have hs1 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12 = _ at hs1
      rw [hs1] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 13‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 11 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13) at h
      have hs1 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12 = _ at hs1
      rw [hs1] at h
      have hs2 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13 = _ at hs2
      rw [hs2] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 14‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14) at h
      have hs1 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 1 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 12 = _ at hs1
      rw [hs1] at h
      have hs2 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13 = _ at hs2
      rw [hs2] at h
      have hs3 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14 = _ at hs3
      rw [hs3] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 15‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15) at h
      have hs2 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 2 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 13 = _ at hs2
      rw [hs2] at h
      have hs3 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14 = _ at hs3
      rw [hs3] at h
      have hs4 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15 = _ at hs4
      rw [hs4] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 16‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16) at h
      have hs3 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 3 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 14 = _ at hs3
      rw [hs3] at h
      have hs4 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15 = _ at hs4
      rw [hs4] at h
      have hs5 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16 = _ at hs5
      rw [hs5] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 17‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17) at h
      have hs4 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 4 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 15 = _ at hs4
      rw [hs4] at h
      have hs5 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16 = _ at hs5
      rw [hs5] at h
      have hs6 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 18‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 18) at h
      have hs5 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 5 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 16 = _ at hs5
      rw [hs5] at h
      have hs6 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
    · change ‖P.coeff 19‖ ≤ (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 18) + (pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 18 + pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 19) at h
      have hs6 := six_pair_block_sum (jetPrefix (jetPrefix b)) 11 (by omega) hb0 6 (by omega) (by omega)
      change pairBlockEnvelope 11 4 (jetPrefix (jetPrefix b)) 17 = _ at hs6
      rw [hs6] at h
      norm_num [sixPairWeight,Finset.sum_range_succ,jetPrefix,b,h0,pairBlockEnvelope,pairBlockBase,jetRestore,hornerMoment,hornerMass] at h
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      linarith only [h,norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10), norm_nonneg (P.coeff 11)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 11 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- Seven-factor weight polynomial, awaiting the uniform envelope identity. -/
def sevenPairWeight (R : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 1 => R^6/720+7*R^5/240+215*R^4/144+3*R^3/16+1081*R^2/180-103*R/60+1
  | 2 => R^6/120+R^5/6+53*R^4/24+6*R^3+527*R^2/60+23*R/6
  | 3 => R^6/48+19*R^5/48+157*R^4/48+167*R^3/16+341*R^2/24+20*R/3
  | 4 => R^6/36+R^5/2+31*R^4/9+21*R^3/2+505*R^2/36+13*R/2
  | 5 => R^6/48+17*R^5/48+107*R^4/48+307*R^3/48+33*R^2/4+15*R/4
  | 6 => R^6/120+2*R^5/15+19*R^4/24+13*R^3/6+27*R^2/10+6*R/5
  | 7 => R^6/720+R^5/48+17*R^4/144+5*R^3/16+137*R^2/360+R/6
  | _ => 0

/-- Seventh binomial coefficient via the sixth. -/
theorem choose_seven_real (n : ℕ) (hn : 7 ≤ n) :
    5040*(n.choose 7 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)*((n : ℝ)-3)*((n : ℝ)-4)*((n : ℝ)-5)*((n : ℝ)-6) := by
  have hs : (n.choose 7 : ℝ)*7 = (n.choose 6 : ℝ)*((n : ℝ)-6) := by
    have he : (n.choose 7 : ℝ)*((6+1 : ℕ) : ℝ) = (n.choose 6 : ℝ)*((n-6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n 6
    rw [Nat.cast_sub (by omega : 6 ≤ n)] at he
    norm_num at he
    exact he
  have h6 := choose_six_real n (by omega)
  have hh := congrArg (fun a : ℝ => a*((n : ℝ)-6)) h6
  nlinarith only [hs,hh]

set_option maxHeartbeats 2000000 in
/-- Uniform first-row comparison for the seven-factor weight polynomial at p≥20. -/
theorem d_first_ge_seven_pair_weight (p k r : ℕ) (hp : 20 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hr : r+k = p+1) :
    sevenPairWeight (r : ℝ) 1 ≤ D p k (p+1) := by
  let R : ℝ := r
  have hr1 : 1 ≤ r := by omega
  have hR : 0 < R := by dsimp only [R]; exact_mod_cast (show 0 < r by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrel := d_first_choose_previous p k r hk hkp hr
  change R*D p k (p+1) = _ at hrel
  change sevenPairWeight R 1 ≤ D p k (p+1)
  apply (mul_le_mul_iff_of_pos_left hR).mp
  rw [hrel]
  by_cases hsmall : r ≤ 9
  · have hC : ((17 : ℕ).choose (r-1) : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r-1) (show 17 ≤ 2*p+1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*(k : ℝ) by positivity)
    have hkmin : (21 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 21 ≤ r+k by omega)
    dsimp only [R]
    interval_cases r <;> norm_num [sevenPairWeight,Nat.choose] at hmul hkmin ⊢ <;> linarith only [hmul,hkmin]
  have hR10 : (10 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast (show 10 ≤ r by omega)
  have hc : ∀ j : ℕ, 7 ≤ j → j ≤ p → (2*p+1).choose 7 ≤ (2*p+1).choose j := by
    intro j hj hjp
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j+1 = 7
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hC : ((2*r+1).choose 7 : ℝ) ≤ ((2*p+1).choose (r-1) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose 7 (show 2*r+1 ≤ 2*p+1 by omega)).trans (hc (r-1) (by omega) (by omega))
  have hmul := mul_le_mul hk' hC (by positivity : 0 ≤ ((2*r+1).choose 7 : ℝ)) (by positivity : 0 ≤ (k : ℝ))
  have hpoly := choose_seven_real (2*r+1) (by omega)
  push_cast at hpoly
  change 5040*((2*r+1).choose 7 : ℝ) = (2*R+1)*(2*R+1-1)*(2*R+1-2)*(2*R+1-3)*(2*R+1-4)*(2*R+1-5)*(2*R+1-6) at hpoly
  have hdiff : 0 ≤ 249*(R-10)^7+15491*(R-10)^6+403515*(R-10)^5+5648825*(R-10)^4+45078516*(R-10)^3+197470364*(R-10)^2+396996960*(R-10)+163699200 := by
    have ht : 0 ≤ R-10 := sub_nonneg.mpr hR10
    positivity
  change R*(R^6/720+7*R^5/240+215*R^4/144+3*R^3/16+1081*R^2/180-103*R/60+1) ≤ _
  have hgap : R*(R^6/720+7*R^5/240+215*R^4/144+3*R^3/16+1081*R^2/180-103*R/60+1) ≤
      2*((2*r+1).choose 7 : ℝ) := by
    nlinarith only [hpoly,hdiff]
  exact hgap.trans (by linarith only [hmul])


/-- The second target row is at least twenty times the first at valence twenty or higher. -/
theorem d_second_ge_twenty_first (p k : ℕ) (hp : 20 ≤ p) (hk : 0 < k) (hkp : k ≤ p) :
    20*D p k (p+1) ≤ D p k (p+2) := by
  have hp' : (20 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hpos : 0 < ((p : ℝ)+2)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (p : ℝ)+2-k by linarith only [hkp']) (show 0 < (p : ℝ)+2+k by linarith only [hp',hk'])]
  have hdiff : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
  have hratio : 20*(((p : ℝ)+2)^2-(k : ℝ)^2) ≤ (2*(p : ℝ)+2)*(((p : ℝ)+1)^2-(k : ℝ)^2) := by
    nlinarith only [mul_nonneg hdiff (show 0 ≤ 2*(p : ℝ)-18 by linarith only [hp']),
      mul_nonneg (show 0 ≤ 2*(p : ℝ)-39 by linarith only [hp']) (show 0 ≤ 2*(p : ℝ)+2 by positivity)]
  have he := d_target_step_identity p k (p+1) hk hkp (by omega)
  push_cast at he
  have hh := mul_le_mul_of_nonneg_right hratio (d_nonneg p k (p+1) hkp (by omega))
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hpos
  nlinarith only [he,hh,ht]

set_option maxHeartbeats 2000000 in
/-- Subsequent seven-factor polynomial weights are bounded by twenty times the first. -/
theorem seven_pair_weight_le_twenty_first (R : ℝ) (hR : 1 ≤ R) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 7) :
    sevenPairWeight R i ≤ 20*sevenPairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  interval_cases i
  · have h : 0 ≤ 98*(R-1)^6+2688*(R-1)^5+151340*(R-1)^4+569100*(R-1)^3+1385762*(R-1)^2+1464372*(R-1)+599760 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 35*(R-1)^6+1155*(R-1)^5+139265*(R-1)^4+512505*(R-1)^3+1246700*(R-1)^2+1300740*(R-1)+529200 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 420*(R-1)^5+135240*(R-1)^4+502740*(R-1)^3+1235640*(R-1)^2+1296120*(R-1)+529200 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 35*(R-1)^6+1365*(R-1)^5+145565*(R-1)^4+555975*(R-1)^3+1371440*(R-1)^2+1458660*(R-1)+599760 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 98*(R-1)^6+2856*(R-1)^5+159320*(R-1)^4+618660*(R-1)^3+1518902*(R-1)^2+1626324*(R-1)+670320 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 133*(R-1)^6+3633*(R-1)^5+166075*(R-1)^4+647955*(R-1)^3+1585192*(R-1)^2+1699572*(R-1)+700560 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]

/-- Uniform comparison of the proposed seven-factor weights with Goodman targets. -/
theorem seven_pair_weight_rows_uniform (p k i : ℕ) (hp : 20 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 7) :
    sevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  have hcast : ((p+1-k : ℕ) : ℝ) = (p : ℝ)+1-k := by
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_seven_pair_weight p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  by_cases h : i = 1
  · subst i
    exact h1
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have h2 := seven_pair_weight_le_twenty_first ((p : ℝ)+1-k) (by linarith only [hkp']) i (by omega) hi'
  have h3 := d_second_ge_twenty_first p k hp hk hkp
  have h4 := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  linarith only [h1,h2,h3,h4]


end Goodman
end
end
