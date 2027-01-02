module

public import Goodman.Global.QuinticPairs

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The saturated opposite-pair factorization is valid in arbitrary degree. -/
theorem opposite_pair_factor_exists (P : Polynomial ℂ) (s : ℂ)
    (hs : s ≠ 0) (he : P.eval s = P.eval (-s)) :
    ∃ Q : Polynomial ℂ, P-C (P.eval s) = (X^2-C (s^2))*Q := by
  classical
  have hne : s ≠ -s := by
    intro h
    apply hs
    linear_combination (1/2 : ℂ)*h
  obtain ⟨Q,hQ⟩ := factor_distinct_roots (P-C (P.eval s)) {s,-s} (by
    intro z hz
    have hz' : z = s ∨ z = -s := by simpa using hz
    rcases hz' with rfl | rfl
    · rw [eval_sub,eval_C,sub_self]
    · rw [eval_sub,eval_C,← he,sub_self])
  have hmem : s ∉ ({-s} : Finset ℂ) := by simpa using hne
  rw [Finset.prod_insert hmem, Finset.prod_singleton] at hQ
  have hfac : (X-C s)*(X-C (-s)) = (X^2-C (s^2) : Polynomial ℂ) := by
    rw [map_neg, map_pow]
    ring
  exact ⟨Q, hQ.trans (by rw [hfac])⟩

/-- Even a coincident opposite pair is saturated: every remaining root
    must be exterior, for every polynomial degree. -/
theorem opposite_factor_exterior (P Q : Polynomial ℂ) (hv : AtMostValent 2 P.eval)
    (w t : ℂ) (ht : ‖t‖ < 1) (hf : P-C w = (X^2-C t)*Q) :
    ∀ a ∈ Q.roots, 1 ≤ ‖a‖ := by
  let s : ℂ := t ^ ((2 : ℂ)⁻¹)
  have hs : s^2 = t := Complex.cpow_nat_inv_pow t (by decide : (2 : ℕ) ≠ 0)
  have hsD : s ∈ disk := by
    change ‖s‖ < 1
    by_contra hn
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hn) 2
    rw [one_pow, ← norm_pow, hs] at hh
    exact (not_lt_of_ge hh) ht
  have hnsD : -s ∈ disk := by
    change ‖-s‖ < 1
    rw [norm_neg]
    exact hsD
  have he : (X-C s)*(X-C (-s)) = (X^2-C t : Polynomial ℂ) := by
    rw [← hs, map_neg, map_pow]
    ring
  exact bivalent_pair_quotient_exterior P Q hv w s (-s) hsD hnsD (by rw [he]; exact hf)

/-- Coefficient relations for any opposite-pair quotient. -/
theorem opposite_factor_coefficients (P Q : Polynomial ℂ) (w t : ℂ)
    (hf : P-C w = (X^2-C t)*Q) :
    P.coeff 1 = -(t*Q.coeff 1) ∧
    ∀ j, P.coeff (j+2) = Q.coeff j-t*Q.coeff (j+2) := by
  constructor
  · have he := congrArg (fun R : Polynomial ℂ => R.coeff 1) hf
    change (P-C w).coeff 1 = ((X^2-C t)*Q).coeff 1 at he
    simp only [coeff_sub, coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), sub_zero,
      sub_mul, coeff_C_mul, coeff_X_pow_mul'] at he
    norm_num at he
    exact he
  · intro j
    have he := congrArg (fun R : Polynomial ℂ => R.coeff (j+2)) hf
    change (P-C w).coeff (j+2) = ((X^2-C t)*Q).coeff (j+2) at he
    rw [coeff_sub, coeff_C_of_ne_zero (by omega : j+2 ≠ 0), sub_zero,
      sub_mul, coeff_sub, coeff_C_mul, coeff_X_pow_mul] at he
    exact he

/-- Every quotient coefficient inherits a constraint in the original low
    coefficient a₂, without estimating any of the unknown high coefficients. -/
theorem opposite_factor_low_jet (P Q : Polynomial ℂ) (hv : AtMostValent 2 P.eval)
    (w t : ℂ) (ht : ‖t‖ < 1) (hf : P-C w = (X^2-C t)*Q)
    (hsmall : (Q.natDegree.choose 2 : ℝ)*‖t‖ ≤ 1) (j : ℕ) :
    (1-(Q.natDegree.choose 2 : ℝ)*‖t‖)*‖Q.coeff j‖ ≤
      (Q.natDegree.choose j : ℝ)*‖P.coeff 2‖ := by
  have hE := opposite_factor_exterior P Q hv w t ht hf
  have h2 := exterior_polynomial_coeff Q hE 2
  have hj := exterior_polynomial_coeff Q hE j
  have he := (opposite_factor_coefficients P Q w t hf).2 0
  change P.coeff 2 = Q.coeff 0-t*Q.coeff 2 at he
  have htri := norm_add_le (P.coeff 2) (t*Q.coeff 2)
  have hq0 : P.coeff 2+t*Q.coeff 2 = Q.coeff 0 := by rw [he]; ring
  rw [hq0, norm_mul] at htri
  have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg t)
  have hbase : (1-(Q.natDegree.choose 2 : ℝ)*‖t‖)*‖Q.coeff 0‖ ≤ ‖P.coeff 2‖ := by
    nlinarith only [htri,hmul]
  have hh := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hsmall)
  have hb := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (Q.natDegree.choose j : ℝ) by positivity)
  nlinarith only [hh,hb]

/-- Eliminate the possibly vanishing small-pair denominator using the
    exact first-coefficient identity. Valid for every degree. -/
theorem opposite_factor_first_moment (P Q : Polynomial ℂ) (hv : AtMostValent 2 P.eval)
    (w t : ℂ) (ht : ‖t‖ < 1) (hf : P-C w = (X^2-C t)*Q)
    (hsmall : (Q.natDegree.choose 2 : ℝ)*‖t‖ ≤ 1) :
    ‖Q.coeff 1‖ ≤ (Q.natDegree.choose 2 : ℝ)*‖P.coeff 1‖+
      (Q.natDegree.choose 1 : ℝ)*‖P.coeff 2‖ := by
  have hh := opposite_factor_low_jet P Q hv w t ht hf hsmall 1
  have he := congrArg norm (opposite_factor_coefficients P Q w t hf).1
  rw [norm_neg,norm_mul] at he
  nlinarith only [hh,he]

end Goodman
end
end
