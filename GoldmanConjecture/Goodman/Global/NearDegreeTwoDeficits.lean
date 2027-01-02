module

public import Goodman.Global.NearDegreeFurtherTail

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_6_degree_13_row_7_balanced (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval)
    (hb : 2045*‖P.coeff 1‖+640*‖P.coeff 2‖+91*‖P.coeff 3‖ ≤ 24*‖P.coeff 4‖+17*‖P.coeff 5‖+5*‖P.coeff 6‖) :
    ‖P.coeff 7‖ ≤ bound 6 7 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 6 5 (by omega) hder hv 7 (by omega)
  change ‖P.coeff 7‖ ≤ pairBlockEnvelope 6 5 b (6+1) at h
  rw [seven_pair_block_sum b 6 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_6_degree_13_row_8_balanced (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval)
    (hb : 1606*‖P.coeff 1‖ ≤ 2986*‖P.coeff 2‖+3058*‖P.coeff 3‖+1524*‖P.coeff 4‖+428*‖P.coeff 5‖+57*‖P.coeff 6‖) :
    ‖P.coeff 8‖ ≤ bound 6 8 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 6 5 (by omega) hder hv 8 (by omega)
  change ‖P.coeff 8‖ ≤ pairBlockEnvelope 6 5 b (6+2) at h
  rw [seven_pair_block_sum b 6 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [sevenPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Both deficit balances suffice for every coefficient at this exact degree. -/
theorem valence_6_degree_13_goodman_two_balances (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval)
    (hb1 : 2045*‖P.coeff 1‖+640*‖P.coeff 2‖+91*‖P.coeff 3‖ ≤ 24*‖P.coeff 4‖+17*‖P.coeff 5‖+5*‖P.coeff 6‖)
    (hb2 : 1606*‖P.coeff 1‖ ≤ 2986*‖P.coeff 2‖+3058*‖P.coeff 3‖+1524*‖P.coeff 4‖+428*‖P.coeff 5‖+57*‖P.coeff 6‖)
    (n : ℕ) (hn : 6 < n) : ‖P.coeff n‖ ≤ bound 6 n P.coeff := by
  by_cases hfirst : n = 7
  · subst n
    exact valence_6_degree_13_row_7_balanced P hd h0 hv hb1
  by_cases hsecond : n = 8
  · subst n
    exact valence_6_degree_13_row_8_balanced P hd h0 hv hb2
  exact polynomial_degree_le_p_add_seven_goodman_tail_three P 6 (by omega) (by omega) h0 hv n (by omega)

/-- Every strict violation belongs to one of the two exact deficit regions. -/
theorem valence_6_degree_13_counterexample_two_rows (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 6 P.eval) (n : ℕ) (hn : 6 < n)
    (hbad : bound 6 n P.coeff < ‖P.coeff n‖) :
    (n = 7 ∧ 24*‖P.coeff 4‖+17*‖P.coeff 5‖+5*‖P.coeff 6‖ < 2045*‖P.coeff 1‖+640*‖P.coeff 2‖+91*‖P.coeff 3‖) ∨
    (n = 8 ∧ 2986*‖P.coeff 2‖+3058*‖P.coeff 3‖+1524*‖P.coeff 4‖+428*‖P.coeff 5‖+57*‖P.coeff 6‖ < 1606*‖P.coeff 1‖) := by
  by_cases hfirst : n = 7
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_6_degree_13_row_7_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases hsecond : n = 8
  · subst n
    refine Or.inr ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_6_degree_13_row_8_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (polynomial_degree_le_p_add_seven_goodman_tail_three P 6 (by omega) (by omega) h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_7_degree_15_row_8_balanced (P : Polynomial ℂ) (hd : P.natDegree = 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 11254*‖P.coeff 1‖+4126*‖P.coeff 2‖+1014*‖P.coeff 3‖+80*‖P.coeff 4‖ ≤ 50*‖P.coeff 5‖+24*‖P.coeff 6‖+6*‖P.coeff 7‖) :
    ‖P.coeff 8‖ ≤ bound 7 8 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 7 6 (by omega) hder hv 8 (by omega)
  change ‖P.coeff 8‖ ≤ pairBlockEnvelope 7 6 b (7+1) at h
  rw [eight_pair_block_sum b 7 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_7_degree_15_row_9_balanced (P : Polynomial ℂ) (hd : P.natDegree = 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 13755*‖P.coeff 1‖ ≤ 9372*‖P.coeff 2‖+13088*‖P.coeff 3‖+8052*‖P.coeff 4‖+3030*‖P.coeff 5‖+688*‖P.coeff 6‖+77*‖P.coeff 7‖) :
    ‖P.coeff 9‖ ≤ bound 7 9 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 7 6 (by omega) hder hv 9 (by omega)
  change ‖P.coeff 9‖ ≤ pairBlockEnvelope 7 6 b (7+2) at h
  rw [eight_pair_block_sum b 7 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [eightPairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Both deficit balances suffice for every coefficient at this exact degree. -/
theorem valence_7_degree_15_goodman_two_balances (P : Polynomial ℂ) (hd : P.natDegree = 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb1 : 11254*‖P.coeff 1‖+4126*‖P.coeff 2‖+1014*‖P.coeff 3‖+80*‖P.coeff 4‖ ≤ 50*‖P.coeff 5‖+24*‖P.coeff 6‖+6*‖P.coeff 7‖)
    (hb2 : 13755*‖P.coeff 1‖ ≤ 9372*‖P.coeff 2‖+13088*‖P.coeff 3‖+8052*‖P.coeff 4‖+3030*‖P.coeff 5‖+688*‖P.coeff 6‖+77*‖P.coeff 7‖)
    (n : ℕ) (hn : 7 < n) : ‖P.coeff n‖ ≤ bound 7 n P.coeff := by
  by_cases hfirst : n = 8
  · subst n
    exact valence_7_degree_15_row_8_balanced P hd h0 hv hb1
  by_cases hsecond : n = 9
  · subst n
    exact valence_7_degree_15_row_9_balanced P hd h0 hv hb2
  exact polynomial_degree_le_p_add_eight_goodman_tail_three P 7 (by omega) (by omega) h0 hv n (by omega)

/-- Every strict violation belongs to one of the two exact deficit regions. -/
theorem valence_7_degree_15_counterexample_two_rows (P : Polynomial ℂ) (hd : P.natDegree = 15)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval) (n : ℕ) (hn : 7 < n)
    (hbad : bound 7 n P.coeff < ‖P.coeff n‖) :
    (n = 8 ∧ 50*‖P.coeff 5‖+24*‖P.coeff 6‖+6*‖P.coeff 7‖ < 11254*‖P.coeff 1‖+4126*‖P.coeff 2‖+1014*‖P.coeff 3‖+80*‖P.coeff 4‖) ∨
    (n = 9 ∧ 9372*‖P.coeff 2‖+13088*‖P.coeff 3‖+8052*‖P.coeff 4‖+3030*‖P.coeff 5‖+688*‖P.coeff 6‖+77*‖P.coeff 7‖ < 13755*‖P.coeff 1‖) := by
  by_cases hfirst : n = 8
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_7_degree_15_row_8_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases hsecond : n = 9
  · subst n
    refine Or.inr ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_7_degree_15_row_9_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (polynomial_degree_le_p_add_eight_goodman_tail_three P 7 (by omega) (by omega) h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_8_degree_17_row_9_balanced (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 61908*‖P.coeff 1‖+24745*‖P.coeff 2‖+7609*‖P.coeff 3‖+1497*‖P.coeff 4‖+41*‖P.coeff 5‖ ≤ 85*‖P.coeff 6‖+32*‖P.coeff 7‖+7*‖P.coeff 8‖) :
    ‖P.coeff 9‖ ≤ bound 8 9 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 7 (by omega) hder hv 9 (by omega)
  change ‖P.coeff 9‖ ≤ pairBlockEnvelope 8 7 b (8+1) at h
  rw [nine_pair_block_sum b 8 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [ninePairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_8_degree_17_row_10_balanced (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 94356*‖P.coeff 1‖ ≤ 21175*‖P.coeff 2‖+51658*‖P.coeff 3‖+38286*‖P.coeff 4‖+17678*‖P.coeff 5‖+5405*‖P.coeff 6‖+1034*‖P.coeff 7‖+100*‖P.coeff 8‖) :
    ‖P.coeff 10‖ ≤ bound 8 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 8 7 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 8 7 b (8+2) at h
  rw [nine_pair_block_sum b 8 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [ninePairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Both deficit balances suffice for every coefficient at this exact degree. -/
theorem valence_8_degree_17_goodman_two_balances (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb1 : 61908*‖P.coeff 1‖+24745*‖P.coeff 2‖+7609*‖P.coeff 3‖+1497*‖P.coeff 4‖+41*‖P.coeff 5‖ ≤ 85*‖P.coeff 6‖+32*‖P.coeff 7‖+7*‖P.coeff 8‖)
    (hb2 : 94356*‖P.coeff 1‖ ≤ 21175*‖P.coeff 2‖+51658*‖P.coeff 3‖+38286*‖P.coeff 4‖+17678*‖P.coeff 5‖+5405*‖P.coeff 6‖+1034*‖P.coeff 7‖+100*‖P.coeff 8‖)
    (n : ℕ) (hn : 8 < n) : ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  by_cases hfirst : n = 9
  · subst n
    exact valence_8_degree_17_row_9_balanced P hd h0 hv hb1
  by_cases hsecond : n = 10
  · subst n
    exact valence_8_degree_17_row_10_balanced P hd h0 hv hb2
  exact polynomial_degree_le_p_add_nine_goodman_tail_three P 8 (by omega) (by omega) h0 hv n (by omega)

/-- Every strict violation belongs to one of the two exact deficit regions. -/
theorem valence_8_degree_17_counterexample_two_rows (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval) (n : ℕ) (hn : 8 < n)
    (hbad : bound 8 n P.coeff < ‖P.coeff n‖) :
    (n = 9 ∧ 85*‖P.coeff 6‖+32*‖P.coeff 7‖+7*‖P.coeff 8‖ < 61908*‖P.coeff 1‖+24745*‖P.coeff 2‖+7609*‖P.coeff 3‖+1497*‖P.coeff 4‖+41*‖P.coeff 5‖) ∨
    (n = 10 ∧ 21175*‖P.coeff 2‖+51658*‖P.coeff 3‖+38286*‖P.coeff 4‖+17678*‖P.coeff 5‖+5405*‖P.coeff 6‖+1034*‖P.coeff 7‖+100*‖P.coeff 8‖ < 94356*‖P.coeff 1‖) := by
  by_cases hfirst : n = 9
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_8_degree_17_row_9_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases hsecond : n = 10
  · subst n
    refine Or.inr ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_8_degree_17_row_10_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (polynomial_degree_le_p_add_nine_goodman_tail_three P 8 (by omega) (by omega) h0 hv n (by omega))) hbad)

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_9_degree_18_row_10_balanced (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 113102*‖P.coeff 1‖+41576*‖P.coeff 2‖+8561*‖P.coeff 3‖ ≤ 1707*‖P.coeff 4‖+2447*‖P.coeff 5‖+1166*‖P.coeff 6‖+339*‖P.coeff 7‖+65*‖P.coeff 8‖+9*‖P.coeff 9‖) :
    ‖P.coeff 10‖ ≤ bound 9 10 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 7 (by omega) hder hv 10 (by omega)
  change ‖P.coeff 10‖ ≤ pairBlockEnvelope 9 7 b (9+1) at h
  rw [nine_pair_block_sum b 9 (by omega) hb0 1 (by omega) (by omega)] at h
  norm_num [ninePairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

set_option maxHeartbeats 3000000 in
/-- Exact finite envelope deficit for this individual coefficient. -/
theorem valence_9_degree_18_row_11_balanced (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 37590*‖P.coeff 1‖ ≤ 248364*‖P.coeff 2‖+296983*‖P.coeff 3‖+211594*‖P.coeff 4‖+106371*‖P.coeff 5‖+38606*‖P.coeff 6‖+9825*‖P.coeff 7‖+1610*‖P.coeff 8‖+135*‖P.coeff 9‖) :
    ‖P.coeff 11‖ ≤ bound 9 11 P.coeff := by
  let b : ℕ → ℝ := fun j => ‖P.coeff j‖
  have hb0 : b 0 = 0 := by simp [b,h0]
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h := polynomial_pair_block_envelope P 9 7 (by omega) hder hv 11 (by omega)
  change ‖P.coeff 11‖ ≤ pairBlockEnvelope 9 7 b (9+2) at h
  rw [nine_pair_block_sum b 9 (by omega) hb0 2 (by omega) (by omega)] at h
  norm_num [ninePairWeight,Finset.sum_range_succ,b] at h
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  linarith only [h,hb]

/-- Both deficit balances suffice for every coefficient at this exact degree. -/
theorem valence_9_degree_18_goodman_two_balances (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb1 : 113102*‖P.coeff 1‖+41576*‖P.coeff 2‖+8561*‖P.coeff 3‖ ≤ 1707*‖P.coeff 4‖+2447*‖P.coeff 5‖+1166*‖P.coeff 6‖+339*‖P.coeff 7‖+65*‖P.coeff 8‖+9*‖P.coeff 9‖)
    (hb2 : 37590*‖P.coeff 1‖ ≤ 248364*‖P.coeff 2‖+296983*‖P.coeff 3‖+211594*‖P.coeff 4‖+106371*‖P.coeff 5‖+38606*‖P.coeff 6‖+9825*‖P.coeff 7‖+1610*‖P.coeff 8‖+135*‖P.coeff 9‖)
    (n : ℕ) (hn : 9 < n) : ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  by_cases hfirst : n = 10
  · subst n
    exact valence_9_degree_18_row_10_balanced P hd h0 hv hb1
  by_cases hsecond : n = 11
  · subst n
    exact valence_9_degree_18_row_11_balanced P hd h0 hv hb2
  exact polynomial_degree_le_p_add_nine_goodman_tail_three P 9 (by omega) (by omega) h0 hv n (by omega)

/-- Every strict violation belongs to one of the two exact deficit regions. -/
theorem valence_9_degree_18_counterexample_two_rows (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval) (n : ℕ) (hn : 9 < n)
    (hbad : bound 9 n P.coeff < ‖P.coeff n‖) :
    (n = 10 ∧ 1707*‖P.coeff 4‖+2447*‖P.coeff 5‖+1166*‖P.coeff 6‖+339*‖P.coeff 7‖+65*‖P.coeff 8‖+9*‖P.coeff 9‖ < 113102*‖P.coeff 1‖+41576*‖P.coeff 2‖+8561*‖P.coeff 3‖) ∨
    (n = 11 ∧ 248364*‖P.coeff 2‖+296983*‖P.coeff 3‖+211594*‖P.coeff 4‖+106371*‖P.coeff 5‖+38606*‖P.coeff 6‖+9825*‖P.coeff 7‖+1610*‖P.coeff 8‖+135*‖P.coeff 9‖ < 37590*‖P.coeff 1‖) := by
  by_cases hfirst : n = 10
  · subst n
    refine Or.inl ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_9_degree_18_row_10_balanced P hd h0 hv (le_of_not_gt h))) hbad
  by_cases hsecond : n = 11
  · subst n
    refine Or.inr ⟨rfl,?_⟩
    by_contra h
    exact (not_lt_of_ge (valence_9_degree_18_row_11_balanced P hd h0 hv (le_of_not_gt h))) hbad
  exact False.elim ((not_lt_of_ge (polynomial_degree_le_p_add_nine_goodman_tail_three P 9 (by omega) (by omega) h0 hv n (by omega))) hbad)


end Goodman
end
end
