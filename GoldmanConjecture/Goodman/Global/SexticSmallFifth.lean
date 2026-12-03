module

public import Goodman.Global.SexticMissingFifth

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- For a sextic opposite pair, a sufficiently small fifth coefficient
    permits simultaneous improvement of both quotient moments. -/
theorem sextic_small_fifth_pair_third (P Q : Polynomial ℂ)
    (hv : AtMostValent 2 P.eval) (hd : Q.natDegree = 4)
    (w t : ℂ) (ht : ‖t‖ < 1) (hf : P-C w = (X^2-C t)*Q)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 2‖/5) :
    ‖P.coeff 3‖ ≤ 4*‖P.coeff 1‖+(53/15)*‖P.coeff 2‖ := by
  have hc := opposite_factor_coefficients P Q w t hf
  have hQ5 : Q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have he5 : P.coeff 5 = Q.coeff 3 := by
    have h := hc.2 3
    rw [hQ5,mul_zero,sub_zero] at h
    exact h
  have hA := congrArg norm hc.1
  rw [norm_neg,norm_mul] at hA
  have h3 := norm_sub_le (Q.coeff 1) (t*Q.coeff 3)
  rw [← hc.2 1,norm_mul,← he5] at h3
  have hE := opposite_factor_exterior P Q hv w t ht hf
  have hTE := mul_le_mul_of_nonneg_right ht.le (norm_nonneg (P.coeff 5))
  have hB := norm_nonneg (P.coeff 2)
  by_cases hT : ‖t‖ ≤ 1/4
  · have h2 := exterior_polynomial_coeff Q hE 2
    rw [hd] at h2
    norm_num [Nat.choose] at h2
    have hP2 := norm_sub_le (Q.coeff 0) (t*Q.coeff 2)
    rw [← hc.2 0,norm_mul] at hP2
    have hT2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg t)
    have hT0 := mul_le_mul_of_nonneg_right hT (norm_nonneg (Q.coeff 0))
    have hq3 : ‖Q.coeff 3‖ ≤ ‖Q.coeff 0‖/2 := by
      rw [← he5]
      nlinarith only [hsmall,hP2,hT2,hT0]
    obtain ⟨hq2,hq1⟩ := exterior_quartic_small_cubic_rows Q hd hE hq3
    have hq0 : P.coeff 2+t*Q.coeff 2 = Q.coeff 0 := by rw [hc.2 0]; ring
    have htri := norm_add_le (P.coeff 2) (t*Q.coeff 2)
    rw [hq0,norm_mul] at htri
    have hq2T := mul_le_mul_of_nonneg_left hq2 (norm_nonneg t)
    have hbase : (1-4*‖t‖)*‖Q.coeff 0‖ ≤ ‖P.coeff 2‖ := by
      nlinarith only [htri,hq2T]
    have hrow := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 1-4*‖t‖ by linarith only [hT])
    have hq1' : 3*‖Q.coeff 1‖ ≤ 12*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
      nlinarith only [hrow,hbase,hA]
    nlinarith only [hq1',h3,hTE,hsmall]
  · have hq1 := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hT)) (norm_nonneg (Q.coeff 1))
    nlinarith only [hq1,hA,h3,hTE,hsmall,hB]

/-- The small-fifth region includes nonzero fifth coefficients; no supplied
    opposite pair or balance assumption on a₁ and a₂ is required. -/
theorem bivalent_sextic_small_fifth_third (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 2‖/5) :
    ‖P.coeff 3‖ ≤ 4*‖P.coeff 1‖+(53/15)*‖P.coeff 2‖ := by
  by_cases h1 : P.coeff 1 = 0
  · obtain ⟨Q,hQ⟩ := (Polynomial.X_pow_dvd_iff).2 (show ∀ j < 2, P.coeff j = 0 by
      intro j hj
      interval_cases j
      · exact h0
      · exact h1)
    have hf : P-C 0 = (X^2-C 0)*Q := by simpa using hQ
    exact sextic_small_fifth_pair_third P Q hv (sextic_pair_quotient_degree P Q hd 0 0 hf)
      0 0 (by simp) hf hsmall
  · by_cases hlarge : 3*‖P.coeff 1‖+‖P.coeff 5‖/3 < ‖P.coeff 3‖
    · obtain ⟨t,ht,hroot⟩ := quadratic_small_root_of_middle (P.coeff 1) (P.coeff 3) (P.coeff 5) h1 hlarge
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
      exact sextic_small_fifth_pair_third P Q hv (sextic_pair_quotient_degree P Q hd (P.eval s) t hQ)
        (P.eval s) t (by linarith only [ht]) hQ hsmall
    · linarith only [le_of_not_gt hlarge,hsmall,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

theorem bivalent_sextic_small_fifth_goodman_third (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 2‖/5) : ‖P.coeff 3‖ ≤ bound 2 3 P.coeff := by
  have h := bivalent_sextic_small_fifth_third P hd h0 hv hsmall
  have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [he]
  linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

end Goodman
end
end
