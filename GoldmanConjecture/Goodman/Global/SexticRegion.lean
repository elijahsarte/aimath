module

public import Goodman.Global.PairConstraints
public import Goodman.Global.JetEnvelope

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Evaluate the already audited coefficientwise envelope at degree six. -/
theorem bivalent_sextic_tail (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 4‖ ≤ 28*‖P.coeff 1‖+6*‖P.coeff 2‖ ∧
    ‖P.coeff 5‖ ≤ 17*‖P.coeff 1‖+4*‖P.coeff 2‖ ∧
    ‖P.coeff 6‖ ≤ 4*‖P.coeff 1‖+‖P.coeff 2‖ := by
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h4 := polynomial_jet_envelope P 2 hder hv 4 (by decide)
  have h5 := polynomial_jet_envelope P 2 hder hv 5 (by decide)
  have h6 := polynomial_jet_envelope P 2 hder hv 6 (by decide)
  norm_num [hd,jetEnvelope,jetRestore,jetPrefix,h0] at h4 h5 h6
  exact ⟨by linarith only [h4], by linarith only [h5], by linarith only [h6]⟩

/-- The fifth and sixth coefficients meet the Goodman target for all
    bivalent sextics, as do all coefficients beyond degree six. -/
theorem bivalent_sextic_goodman_from_five (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (n : ℕ) (hn : 5 ≤ n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  obtain ⟨_,h5,h6⟩ := bivalent_sextic_tail P hd h0 hv
  by_cases hn5 : n = 5
  · subst n
    have hD : bound 2 5 P.coeff = 35*‖P.coeff 1‖+20*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [hD]
    linarith only [h5,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  · by_cases hn6 : n = 6
    · subst n
      have hD : bound 2 6 P.coeff = 64*‖P.coeff 1‖+35*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [hD]
      linarith only [h6,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
    · have hz : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz,norm_zero]
      unfold bound
      exact Finset.sum_nonneg (fun j hj => mul_nonneg
        (d_nonneg 2 (j+1) n (by have hlt := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- The fourth coefficient also meets the Goodman target in a specified
    coefficient region. No third-coefficient claim is made here. -/
theorem bivalent_sextic_fourth_balanced (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hb : 3*‖P.coeff 1‖ ≤ ‖P.coeff 2‖) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have h4 := (bivalent_sextic_tail P hd h0 hv).1
  have hD : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [hD]
  linarith only [h4,hb]

/-- Third coefficient bound from a small opposite pair in a sextic.
    Retains the fifth coefficient rather than replacing it with a maximum. -/
theorem bivalent_sextic_small_pair_third (P Q : Polynomial ℂ)
    (hv : AtMostValent 2 P.eval) (hd : Q.natDegree = 4)
    (w t : ℂ) (ht : ‖t‖ ≤ 1/6) (hf : P-C w = (X^2-C t)*Q) :
    ‖P.coeff 3‖ ≤ 6*‖P.coeff 1‖+4*‖P.coeff 2‖+‖P.coeff 5‖/6 := by
  have hs : (Q.natDegree.choose 2 : ℝ)*‖t‖ ≤ 1 := by
    rw [hd]
    norm_num [Nat.choose]
    linarith only [ht]
  have h := opposite_factor_first_moment P Q hv w t (by linarith only [ht]) hf hs
  rw [hd] at h
  norm_num [Nat.choose] at h
  have hrel := (opposite_factor_coefficients P Q w t hf).2
  have hQ5 : Q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have he5 : P.coeff 5 = Q.coeff 3 := by
    have hh := hrel 3
    rw [hQ5,mul_zero,sub_zero] at hh
    exact hh
  have he3 : P.coeff 3 = Q.coeff 1-t*Q.coeff 3 := hrel 1
  have htri := norm_sub_le (Q.coeff 1) (t*Q.coeff 3)
  rw [← he3,norm_mul,← he5] at htri
  have hscale := mul_le_mul_of_nonneg_right ht (norm_nonneg (P.coeff 5))
  linarith only [h,htri,hscale]

/-- Rescale the audited quadratic root localization to radius one sixth. -/
theorem quadratic_sixth_root_of_middle (a b c : ℂ) (ha : a ≠ 0)
    (hlarge : 6*‖a‖+‖c‖/6 < ‖b‖) :
    ∃ t : ℂ, ‖t‖ < 1/6 ∧ a+b*t+c*t^2 = 0 := by
  have h : 3*‖a‖+‖c/4‖/3 < ‖b/2‖ := by
    rw [norm_div,norm_div]
    norm_num
    linarith only [hlarge]
  obtain ⟨u,hu,he⟩ := quadratic_small_root_of_middle a (b/2) (c/4) ha h
  refine ⟨u/2, ?_, ?_⟩
  · rw [norm_div]
    norm_num
    linarith only [hu]
  · linear_combination he

/-- The third-coefficient bound holds without a small-pair assumption:
    failure of the localization threshold already gives the inequality. -/
theorem bivalent_sextic_third_uniform (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 3‖ ≤ 6*‖P.coeff 1‖+4*‖P.coeff 2‖+‖P.coeff 5‖/6 := by
  by_cases h1 : P.coeff 1 = 0
  · have hh := saturated_origin_coeff_bound P 2 hv (by
      intro j hj
      interval_cases j
      · exact h0
      · exact h1) 1
    rw [hd] at hh
    norm_num [Nat.choose] at hh
    rw [h1,norm_zero]
    linarith only [hh,norm_nonneg (P.coeff 5)]
  · by_cases hlarge : 6*‖P.coeff 1‖+‖P.coeff 5‖/6 < ‖P.coeff 3‖
    · obtain ⟨t,ht,hroot⟩ := quadratic_sixth_root_of_middle (P.coeff 1) (P.coeff 3) (P.coeff 5) h1 hlarge
      have ht0 : t ≠ 0 := by
        intro hz
        exact h1 (by simpa [hz] using hroot)
      let s : ℂ := t ^ ((2 : ℂ)⁻¹)
      have hs : s^2 = t := Complex.cpow_nat_inv_pow t (by decide : (2 : ℕ) ≠ 0)
      have hs0 : s ≠ 0 := by
        intro hz
        apply ht0
        rw [← hs,hz]
        norm_num
      have he : P.eval s = P.eval (-s) := by
        rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,hd]
        simp only [Finset.sum_range_succ,Finset.sum_range_zero]
        rw [← hs] at hroot
        linear_combination (2*s)*hroot
      obtain ⟨Q,hQ⟩ := opposite_pair_factor_exists P s hs0 he
      rw [hs] at hQ
      have hP : P-C (P.eval s) ≠ 0 := by
        intro hz
        have hh := congrArg Polynomial.natDegree hz
        rw [natDegree_sub_C,hd,natDegree_zero] at hh
        omega
      have hQ0 : Q ≠ 0 := by
        intro hz
        apply hP
        rw [hQ,hz,mul_zero]
      have hdF : (X^2-C t : Polynomial ℂ).natDegree = 2 := by
        rw [natDegree_sub_C,natDegree_X_pow]
      have hF0 : (X^2-C t : Polynomial ℂ) ≠ 0 := by
        intro hz
        rw [hz,natDegree_zero] at hdF
        omega
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [natDegree_sub_C,hd,natDegree_mul hF0 hQ0,hdF] at hdeg
      exact bivalent_sextic_small_pair_third P Q hv (by omega) (P.eval s) t ht.le hQ
    · linarith only [le_of_not_gt hlarge,norm_nonneg (P.coeff 2)]

end Goodman
end
end
