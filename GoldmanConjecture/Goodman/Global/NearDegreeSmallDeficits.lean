module

public import Goodman.Global.NearDegreeSmallValence

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_3_degree_9_row_4_balanced (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hb : 90*‖P.coeff 1‖+19*‖P.coeff 2‖ ≤ 0) :
    ‖P.coeff 4‖ ≤ bound 3 4 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 3 4 (by omega) hder hv 4 (by omega)
  change ‖P.coeff 4‖ ≤ pairBlockEnvelope 3 4 b (3+1) at h
  rw [six_pair_block_sum b 3 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_3_degree_9_row_5_balanced (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hb : 86*‖P.coeff 1‖+7*‖P.coeff 2‖ ≤ 3*‖P.coeff 3‖) :
    ‖P.coeff 5‖ ≤ bound 3 5 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 3 4 (by omega) hder hv 5 (by omega)
  change ‖P.coeff 5‖ ≤ pairBlockEnvelope 3 4 b (3+2) at h
  rw [six_pair_block_sum b 3 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_3_degree_9_row_6_balanced (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hb : 64*‖P.coeff 1‖ ≤ 41*‖P.coeff 2‖+18*‖P.coeff 3‖) :
    ‖P.coeff 6‖ ≤ bound 3 6 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 3 4 (by omega) hder hv 6 (by omega)
  change ‖P.coeff 6‖ ≤ pairBlockEnvelope 3 4 b (3+3) at h
  rw [six_pair_block_sum b 3 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exceptional row balances and the certified tail cover all indices. -/
theorem valence_3_degree_9_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hb1 : 90*‖P.coeff 1‖+19*‖P.coeff 2‖ ≤ 0)
    (hb2 : 86*‖P.coeff 1‖+7*‖P.coeff 2‖ ≤ 3*‖P.coeff 3‖)
    (hb3 : 64*‖P.coeff 1‖ ≤ 41*‖P.coeff 2‖+18*‖P.coeff 3‖)
    (n : ℕ) (hn : 3 < n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases h1 : n = 4
  · subst n
    exact valence_3_degree_9_row_4_balanced P hd h0 hv hb1
  by_cases h2 : n = 5
  · subst n
    exact valence_3_degree_9_row_5_balanced P hd h0 hv hb2
  by_cases h3 : n = 6
  · subst n
    exact valence_3_degree_9_row_6_balanced P hd h0 hv hb3
  exact valence_3_degree_9_goodman_tail_4 P hd h0 hv n (by omega)

/-- A strict violation lies in one of the exact exceptional-row deficit regions. -/
theorem valence_3_degree_9_counterexample_deficits (P : Polynomial ℂ) (hd : P.natDegree = 9)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval) (n : ℕ) (hn : 3 < n)
    (hbad : bound 3 n P.coeff < ‖P.coeff n‖) :
    (n = 4 ∧ 0 < 90*‖P.coeff 1‖+19*‖P.coeff 2‖) ∨
    (n = 5 ∧ 3*‖P.coeff 3‖ < 86*‖P.coeff 1‖+7*‖P.coeff 2‖) ∨
    (n = 6 ∧ 41*‖P.coeff 2‖+18*‖P.coeff 3‖ < 64*‖P.coeff 1‖) := by
  by_cases h1 : n = 4
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_3_degree_9_row_4_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h2 : n = 5
  · subst n
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    by_contra h
    exact (not_lt_of_ge (valence_3_degree_9_row_5_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h3 : n = 6
  · subst n
    refine Or.inr (Or.inr (⟨rfl,?_⟩))
    by_contra h
    exact (not_lt_of_ge (valence_3_degree_9_row_6_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (valence_3_degree_9_goodman_tail_4 P hd h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_4_degree_10_row_5_balanced (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 103*‖P.coeff 1‖+28*‖P.coeff 2‖+3*‖P.coeff 3‖ ≤ ‖P.coeff 4‖) :
    ‖P.coeff 5‖ ≤ bound 4 5 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 4 4 (by omega) hder hv 5 (by omega)
  change ‖P.coeff 5‖ ≤ pairBlockEnvelope 4 4 b (4+1) at h
  rw [six_pair_block_sum b 4 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_4_degree_10_row_6_balanced (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 296*‖P.coeff 1‖ ≤ 73*‖P.coeff 2‖+82*‖P.coeff 3‖+21*‖P.coeff 4‖) :
    ‖P.coeff 6‖ ≤ bound 4 6 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 4 4 (by omega) hder hv 6 (by omega)
  change ‖P.coeff 6‖ ≤ pairBlockEnvelope 4 4 b (4+2) at h
  rw [six_pair_block_sum b 4 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exceptional row balances and the certified tail cover all indices. -/
theorem valence_4_degree_10_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb1 : 103*‖P.coeff 1‖+28*‖P.coeff 2‖+3*‖P.coeff 3‖ ≤ ‖P.coeff 4‖)
    (hb2 : 296*‖P.coeff 1‖ ≤ 73*‖P.coeff 2‖+82*‖P.coeff 3‖+21*‖P.coeff 4‖)
    (n : ℕ) (hn : 4 < n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases h1 : n = 5
  · subst n
    exact valence_4_degree_10_row_5_balanced P hd h0 hv hb1
  by_cases h2 : n = 6
  · subst n
    exact valence_4_degree_10_row_6_balanced P hd h0 hv hb2
  exact valence_4_degree_10_goodman_tail_3 P hd h0 hv n (by omega)

/-- A strict violation lies in one of the exact exceptional-row deficit regions. -/
theorem valence_4_degree_10_counterexample_deficits (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval) (n : ℕ) (hn : 4 < n)
    (hbad : bound 4 n P.coeff < ‖P.coeff n‖) :
    (n = 5 ∧ ‖P.coeff 4‖ < 103*‖P.coeff 1‖+28*‖P.coeff 2‖+3*‖P.coeff 3‖) ∨
    (n = 6 ∧ 73*‖P.coeff 2‖+82*‖P.coeff 3‖+21*‖P.coeff 4‖ < 296*‖P.coeff 1‖) := by
  by_cases h1 : n = 5
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_4_degree_10_row_5_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h2 : n = 6
  · subst n
    refine Or.inr (⟨rfl,?_⟩)
    by_contra h
    exact (not_lt_of_ge (valence_4_degree_10_row_6_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (valence_4_degree_10_goodman_tail_3 P hd h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_11_row_6_balanced (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 368*‖P.coeff 1‖+83*‖P.coeff 2‖ ≤ 6*‖P.coeff 3‖+11*‖P.coeff 4‖+4*‖P.coeff 5‖) :
    ‖P.coeff 6‖ ≤ bound 5 6 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 4 (by omega) hder hv 6 (by omega)
  change ‖P.coeff 6‖ ≤ pairBlockEnvelope 5 4 b (5+1) at h
  rw [six_pair_block_sum b 5 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_11_row_7_balanced (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 55*‖P.coeff 1‖ ≤ 824*‖P.coeff 2‖+649*‖P.coeff 3‖+242*‖P.coeff 4‖+40*‖P.coeff 5‖) :
    ‖P.coeff 7‖ ≤ bound 5 7 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 4 (by omega) hder hv 7 (by omega)
  change ‖P.coeff 7‖ ≤ pairBlockEnvelope 5 4 b (5+2) at h
  rw [six_pair_block_sum b 5 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [sixPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exceptional row balances and the certified tail cover all indices. -/
theorem valence_5_degree_11_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb1 : 368*‖P.coeff 1‖+83*‖P.coeff 2‖ ≤ 6*‖P.coeff 3‖+11*‖P.coeff 4‖+4*‖P.coeff 5‖)
    (hb2 : 55*‖P.coeff 1‖ ≤ 824*‖P.coeff 2‖+649*‖P.coeff 3‖+242*‖P.coeff 4‖+40*‖P.coeff 5‖)
    (n : ℕ) (hn : 5 < n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases h1 : n = 6
  · subst n
    exact valence_5_degree_11_row_6_balanced P hd h0 hv hb1
  by_cases h2 : n = 7
  · subst n
    exact valence_5_degree_11_row_7_balanced P hd h0 hv hb2
  exact valence_5_degree_11_goodman_tail_3 P hd h0 hv n (by omega)

/-- A strict violation lies in one of the exact exceptional-row deficit regions. -/
theorem valence_5_degree_11_counterexample_deficits (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval) (n : ℕ) (hn : 5 < n)
    (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    (n = 6 ∧ 6*‖P.coeff 3‖+11*‖P.coeff 4‖+4*‖P.coeff 5‖ < 368*‖P.coeff 1‖+83*‖P.coeff 2‖) ∨
    (n = 7 ∧ 824*‖P.coeff 2‖+649*‖P.coeff 3‖+242*‖P.coeff 4‖+40*‖P.coeff 5‖ < 55*‖P.coeff 1‖) := by
  by_cases h1 : n = 6
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_11_row_6_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h2 : n = 7
  · subst n
    refine Or.inr (⟨rfl,?_⟩)
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_11_row_7_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (valence_5_degree_11_goodman_tail_3 P hd h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_4_degree_11_row_5_balanced (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 478*‖P.coeff 1‖+136*‖P.coeff 2‖+21*‖P.coeff 3‖ ≤ ‖P.coeff 4‖) :
    ‖P.coeff 5‖ ≤ bound 4 5 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 4 5 (by omega) hder hv 5 (by omega)
  change ‖P.coeff 5‖ ≤ pairBlockEnvelope 4 5 b (4+1) at h
  rw [seven_pair_block_sum b 4 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_4_degree_11_row_6_balanced (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 1022*‖P.coeff 1‖+163*‖P.coeff 2‖ ≤ 28*‖P.coeff 3‖+15*‖P.coeff 4‖) :
    ‖P.coeff 6‖ ≤ bound 4 6 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 4 5 (by omega) hder hv 6 (by omega)
  change ‖P.coeff 6‖ ≤ pairBlockEnvelope 4 5 b (4+2) at h
  rw [seven_pair_block_sum b 4 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_4_degree_11_row_7_balanced (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 1095*‖P.coeff 1‖ ≤ 426*‖P.coeff 2‖+374*‖P.coeff 3‖+85*‖P.coeff 4‖) :
    ‖P.coeff 7‖ ≤ bound 4 7 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 4 5 (by omega) hder hv 7 (by omega)
  change ‖P.coeff 7‖ ≤ pairBlockEnvelope 4 5 b (4+3) at h
  rw [seven_pair_block_sum b 4 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exceptional row balances and the certified tail cover all indices. -/
theorem valence_4_degree_11_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb1 : 478*‖P.coeff 1‖+136*‖P.coeff 2‖+21*‖P.coeff 3‖ ≤ ‖P.coeff 4‖)
    (hb2 : 1022*‖P.coeff 1‖+163*‖P.coeff 2‖ ≤ 28*‖P.coeff 3‖+15*‖P.coeff 4‖)
    (hb3 : 1095*‖P.coeff 1‖ ≤ 426*‖P.coeff 2‖+374*‖P.coeff 3‖+85*‖P.coeff 4‖)
    (n : ℕ) (hn : 4 < n) : ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  by_cases h1 : n = 5
  · subst n
    exact valence_4_degree_11_row_5_balanced P hd h0 hv hb1
  by_cases h2 : n = 6
  · subst n
    exact valence_4_degree_11_row_6_balanced P hd h0 hv hb2
  by_cases h3 : n = 7
  · subst n
    exact valence_4_degree_11_row_7_balanced P hd h0 hv hb3
  exact valence_4_degree_11_goodman_tail_4 P hd h0 hv n (by omega)

/-- A strict violation lies in one of the exact exceptional-row deficit regions. -/
theorem valence_4_degree_11_counterexample_deficits (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval) (n : ℕ) (hn : 4 < n)
    (hbad : bound 4 n P.coeff < ‖P.coeff n‖) :
    (n = 5 ∧ ‖P.coeff 4‖ < 478*‖P.coeff 1‖+136*‖P.coeff 2‖+21*‖P.coeff 3‖) ∨
    (n = 6 ∧ 28*‖P.coeff 3‖+15*‖P.coeff 4‖ < 1022*‖P.coeff 1‖+163*‖P.coeff 2‖) ∨
    (n = 7 ∧ 426*‖P.coeff 2‖+374*‖P.coeff 3‖+85*‖P.coeff 4‖ < 1095*‖P.coeff 1‖) := by
  by_cases h1 : n = 5
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_4_degree_11_row_5_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h2 : n = 6
  · subst n
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    by_contra h
    exact (not_lt_of_ge (valence_4_degree_11_row_6_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h3 : n = 7
  · subst n
    refine Or.inr (Or.inr (⟨rfl,?_⟩))
    by_contra h
    exact (not_lt_of_ge (valence_4_degree_11_row_7_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (valence_4_degree_11_goodman_tail_4 P hd h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_12_row_6_balanced (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 1080*‖P.coeff 1‖+355*‖P.coeff 2‖+74*‖P.coeff 3‖+4*‖P.coeff 4‖ ≤ 3*‖P.coeff 5‖) :
    ‖P.coeff 6‖ ≤ bound 5 6 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 5 (by omega) hder hv 6 (by omega)
  change ‖P.coeff 6‖ ≤ pairBlockEnvelope 5 5 b (5+1) at h
  rw [seven_pair_block_sum b 5 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_12_row_7_balanced (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 1865*‖P.coeff 1‖ ≤ 98*‖P.coeff 2‖+413*‖P.coeff 3‖+188*‖P.coeff 4‖+34*‖P.coeff 5‖) :
    ‖P.coeff 7‖ ≤ bound 5 7 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 5 (by omega) hder hv 7 (by omega)
  change ‖P.coeff 7‖ ≤ pairBlockEnvelope 5 5 b (5+2) at h
  rw [seven_pair_block_sum b 5 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exceptional row balances and the certified tail cover all indices. -/
theorem valence_5_degree_12_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb1 : 1080*‖P.coeff 1‖+355*‖P.coeff 2‖+74*‖P.coeff 3‖+4*‖P.coeff 4‖ ≤ 3*‖P.coeff 5‖)
    (hb2 : 1865*‖P.coeff 1‖ ≤ 98*‖P.coeff 2‖+413*‖P.coeff 3‖+188*‖P.coeff 4‖+34*‖P.coeff 5‖)
    (n : ℕ) (hn : 5 < n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases h1 : n = 6
  · subst n
    exact valence_5_degree_12_row_6_balanced P hd h0 hv hb1
  by_cases h2 : n = 7
  · subst n
    exact valence_5_degree_12_row_7_balanced P hd h0 hv hb2
  exact valence_5_degree_12_goodman_tail_3 P hd h0 hv n (by omega)

/-- A strict violation lies in one of the exact exceptional-row deficit regions. -/
theorem valence_5_degree_12_counterexample_deficits (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval) (n : ℕ) (hn : 5 < n)
    (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    (n = 6 ∧ 3*‖P.coeff 5‖ < 1080*‖P.coeff 1‖+355*‖P.coeff 2‖+74*‖P.coeff 3‖+4*‖P.coeff 4‖) ∨
    (n = 7 ∧ 98*‖P.coeff 2‖+413*‖P.coeff 3‖+188*‖P.coeff 4‖+34*‖P.coeff 5‖ < 1865*‖P.coeff 1‖) := by
  by_cases h1 : n = 6
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_12_row_6_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h2 : n = 7
  · subst n
    refine Or.inr (⟨rfl,?_⟩)
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_12_row_7_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (valence_5_degree_12_goodman_tail_3 P hd h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_13_row_6_balanced (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 2520*‖P.coeff 1‖+825*‖P.coeff 2‖+190*‖P.coeff 3‖+22*‖P.coeff 4‖ ≤ 2*‖P.coeff 5‖) :
    ‖P.coeff 6‖ ≤ bound 5 6 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 6 (by omega) hder hv 6 (by omega)
  change ‖P.coeff 6‖ ≤ pairBlockEnvelope 5 6 b (5+1) at h
  rw [eight_pair_block_sum b 5 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_13_row_7_balanced (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 5777*‖P.coeff 1‖+1292*‖P.coeff 2‖ ≤ 21*‖P.coeff 3‖+112*‖P.coeff 4‖+27*‖P.coeff 5‖) :
    ‖P.coeff 7‖ ≤ bound 5 7 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 6 (by omega) hder hv 7 (by omega)
  change ‖P.coeff 7‖ ≤ pairBlockEnvelope 5 6 b (5+2) at h
  rw [eight_pair_block_sum b 5 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for a potentially exceptional row. -/
theorem valence_5_degree_13_row_8_balanced (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 3926*‖P.coeff 1‖ ≤ 806*‖P.coeff 2‖+1260*‖P.coeff 3‖+511*‖P.coeff 4‖+82*‖P.coeff 5‖) :
    ‖P.coeff 8‖ ≤ bound 5 8 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 5 6 (by omega) hder hv 8 (by omega)
  change ‖P.coeff 8‖ ≤ pairBlockEnvelope 5 6 b (5+3) at h
  rw [eight_pair_block_sum b 5 (by omega) hb0 3 (by omega) (by omega)] at h
  norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- The exceptional row balances and the certified tail cover all indices. -/
theorem valence_5_degree_13_goodman_all_balances (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb1 : 2520*‖P.coeff 1‖+825*‖P.coeff 2‖+190*‖P.coeff 3‖+22*‖P.coeff 4‖ ≤ 2*‖P.coeff 5‖)
    (hb2 : 5777*‖P.coeff 1‖+1292*‖P.coeff 2‖ ≤ 21*‖P.coeff 3‖+112*‖P.coeff 4‖+27*‖P.coeff 5‖)
    (hb3 : 3926*‖P.coeff 1‖ ≤ 806*‖P.coeff 2‖+1260*‖P.coeff 3‖+511*‖P.coeff 4‖+82*‖P.coeff 5‖)
    (n : ℕ) (hn : 5 < n) : ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  by_cases h1 : n = 6
  · subst n
    exact valence_5_degree_13_row_6_balanced P hd h0 hv hb1
  by_cases h2 : n = 7
  · subst n
    exact valence_5_degree_13_row_7_balanced P hd h0 hv hb2
  by_cases h3 : n = 8
  · subst n
    exact valence_5_degree_13_row_8_balanced P hd h0 hv hb3
  exact valence_5_degree_13_goodman_tail_4 P hd h0 hv n (by omega)

/-- A strict violation lies in one of the exact exceptional-row deficit regions. -/
theorem valence_5_degree_13_counterexample_deficits (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval) (n : ℕ) (hn : 5 < n)
    (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    (n = 6 ∧ 2*‖P.coeff 5‖ < 2520*‖P.coeff 1‖+825*‖P.coeff 2‖+190*‖P.coeff 3‖+22*‖P.coeff 4‖) ∨
    (n = 7 ∧ 21*‖P.coeff 3‖+112*‖P.coeff 4‖+27*‖P.coeff 5‖ < 5777*‖P.coeff 1‖+1292*‖P.coeff 2‖) ∨
    (n = 8 ∧ 806*‖P.coeff 2‖+1260*‖P.coeff 3‖+511*‖P.coeff 4‖+82*‖P.coeff 5‖ < 3926*‖P.coeff 1‖) := by
  by_cases h1 : n = 6
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_13_row_6_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h2 : n = 7
  · subst n
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_13_row_7_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases h3 : n = 8
  · subst n
    refine Or.inr (Or.inr (⟨rfl,?_⟩))
    by_contra h
    exact (not_lt_of_ge (valence_5_degree_13_row_8_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (valence_5_degree_13_goodman_tail_4 P hd h0 hv n (by omega))) hbad)

end Goodman
end
end
