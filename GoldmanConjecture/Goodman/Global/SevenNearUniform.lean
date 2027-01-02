module

public import Goodman.Global.SevenNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

theorem d_first_ge_seven_pair_weight_medium (p k r : ℕ) (hp : 12 ≤ p) (hk : 0 < k)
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
    have hkmin : (13 : ℝ) ≤ (r : ℝ)+k := by exact_mod_cast (show 13 ≤ r+k by omega)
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

set_option maxHeartbeats 2000000 in
/-- On the bounded reciprocal-index interval, ten times row one dominates all tail weights. -/
theorem seven_pair_weight_le_ten_first_bounded (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ 20)
    (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 7) : sevenPairWeight R i ≤ 10*sevenPairWeight R 1 := by
  have hx : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hy : 0 ≤ 20-R := sub_nonneg.mpr hR'
  interval_cases i
  · have h : 0 ≤ 35280+86916*(R-1)^1+83926*(R-1)^2+34650*(R-1)^3+9670*(R-1)^4+114*(R-1)^5+4*(R-1)^6 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 25200+63540*(R-1)^1+64060*(R-1)^2+26565*(R-1)^3+4145*(R-1)^4+5*(20-R)*(R-1)^5+200*(20-R)*(R-1)^4 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 25200+62880*(R-1)^1+62480*(R-1)^2+20800*(R-1)^3+10*(20-R)*(R-1)^5+400*(20-R)*(R-1)^4+230*(20-R)*(R-1)^3 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 35280+86100*(R-1)^1+81880*(R-1)^2+32775*(R-1)^3+5615*(R-1)^4+5*(20-R)*(R-1)^5+170*(20-R)*(R-1)^4 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 45360+110052*(R-1)^1+102946*(R-1)^2+41730*(R-1)^3+10810*(R-1)^4+138*(R-1)^5+4*(R-1)^6 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]
  · have h : 0 ≤ 49680+120516*(R-1)^1+112416*(R-1)^2+45915*(R-1)^3+11775*(R-1)^4+249*(R-1)^5+9*(R-1)^6 := by positivity
    norm_num [sevenPairWeight]
    nlinarith only [h]

/-- Uniform seven-factor domination already holds at valence twelve. -/
theorem seven_pair_weight_rows_medium (p k i : ℕ) (hp : 12 ≤ p) (hk : 0 < k)
    (hkp : k ≤ p) (hi : 0 < i) (hi' : i ≤ 7) :
    sevenPairWeight ((p : ℝ)+1-k) i ≤ D p k (p+i) := by
  by_cases hlarge : 20 ≤ p
  · exact seven_pair_weight_rows_uniform p k i hlarge hk hkp hi hi'
  have hcast : ((p+1-k : ℕ) : ℝ) = (p : ℝ)+1-k := by
    rw [Nat.cast_sub (by omega : k ≤ p+1),Nat.cast_add,Nat.cast_one]
  have h1 := d_first_ge_seven_pair_weight_medium p k (p+1-k) hp hk hkp (by omega)
  rw [hcast] at h1
  by_cases h : i = 1
  · subst i
    exact h1
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (p : ℝ) ≤ 19 := by exact_mod_cast (show p ≤ 19 by omega)
  have h2 := seven_pair_weight_le_ten_first_bounded ((p : ℝ)+1-k)
    (by linarith only [hkp']) (by linarith only [hk',hp']) i (by omega) hi'
  have h3 := d_second_ge_ten_first p k (by omega) hk hkp
  have h4 := d_target_mono p k (p+2) (p+i) hk hkp (by omega) (by omega)
  linarith only [h1,h2,h3,h4]

theorem polynomial_degree_le_p_add_seven_goodman_medium (P : Polynomial ℂ) (p : ℕ) (hp : 12 ≤ p)
    (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+6
  · exact polynomial_degree_le_p_add_six_goodman P p (by omega) hsmall h0 hv n hn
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
    have hw := seven_pair_weight_rows_medium p (j+1) (n-p) hp (by omega) hjp (by omega) (by omega)
    rw [he] at hw
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg p (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))

/-- All normalized at-most-p-valent polynomials with seven extra degrees, for p >= 9. -/
theorem polynomial_degree_le_p_add_seven_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 9 ≤ p)
    (hd : P.natDegree ≤ p+7) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases h9 : p = 9
  · subst p
    exact valence_9_degree_16_goodman_all P (by omega) h0 hv n (by omega)
  by_cases h10 : p = 10
  · subst p
    exact valence_10_degree_17_goodman_all P (by omega) h0 hv n (by omega)
  by_cases h11 : p = 11
  · subst p
    exact valence_11_degree_18_goodman_all P (by omega) h0 hv n (by omega)
  exact polynomial_degree_le_p_add_seven_goodman_medium P p (by omega) hd h0 hv n hn

/-- A normalized polynomial counterexample for p >= 9 requires at least eight extra degrees. -/
theorem polynomial_counterexample_degree_eight_lower_all (P : Polynomial ℂ) (p n : ℕ) (hp : 9 ≤ p)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) : p+8 ≤ P.natDegree := by
  by_contra h
  exact (not_lt_of_ge (polynomial_degree_le_p_add_seven_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
