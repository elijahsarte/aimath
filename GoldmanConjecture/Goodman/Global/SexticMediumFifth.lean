module

public import Goodman.Global.SexticSmallFifthComplete
public import Goodman.Global.PairBlockEnvelope

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A small opposite pair makes the first two quotient moments smaller even
    when the fifth coefficient is comparable to the first coefficient. -/
theorem sextic_medium_fifth_pair_third (P Q : Polynomial ℂ)
    (hv : AtMostValent 2 P.eval) (hd : Q.natDegree = 4)
    (w t : ℂ) (ht : ‖t‖ ≤ 1/3) (hf : P-C w = (X^2-C t)*Q)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 1‖+‖P.coeff 2‖/7) :
    ‖P.coeff 3‖ ≤ 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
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
  have hE := opposite_factor_exterior P Q hv w t (by linarith only [ht]) hf
  have hTE := mul_le_mul_of_nonneg_right ht (norm_nonneg (P.coeff 5))
  have hB := norm_nonneg (P.coeff 2)
  by_cases hT : ‖t‖ ≤ 3/14
  · have h1 := exterior_polynomial_coeff Q hE 1
    have h2 := exterior_polynomial_coeff Q hE 2
    rw [hd] at h1 h2
    norm_num [Nat.choose] at h1 h2
    have hP2 := norm_sub_le (Q.coeff 0) (t*Q.coeff 2)
    rw [← hc.2 0,norm_mul] at hP2
    have hT1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg t)
    have hT2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg t)
    have hT0 := mul_le_mul_of_nonneg_right hT (norm_nonneg (Q.coeff 0))
    have hq3 : ‖Q.coeff 3‖ ≤ (32/27)*‖Q.coeff 0‖ := by
      rw [← he5]
      nlinarith only [hsmall,hA,hP2,hT1,hT2,hT0,norm_nonneg (Q.coeff 0)]
    obtain ⟨hq2,hq1⟩ := exterior_quartic_medium_cubic_rows Q hd hE hq3
    have hq0 : P.coeff 2+t*Q.coeff 2 = Q.coeff 0 := by rw [hc.2 0]; ring
    have htri := norm_add_le (P.coeff 2) (t*Q.coeff 2)
    rw [hq0,norm_mul] at htri
    have hq2T := mul_le_mul_of_nonneg_left hq2 (norm_nonneg t)
    have hbase : (1-(14/3)*‖t‖)*‖Q.coeff 0‖ ≤ ‖P.coeff 2‖ := by
      nlinarith only [htri,hq2T]
    have hrow := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 1-(14/3)*‖t‖ by linarith only [hT])
    have hq1' : ‖Q.coeff 1‖ ≤ (14/3)*‖P.coeff 1‖+(32/9)*‖P.coeff 2‖ := by
      nlinarith only [hrow,hbase,hA]
    nlinarith only [hq1',h3,hTE,hsmall,hB]
  · have hq1 := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hT)) (norm_nonneg (Q.coeff 1))
    nlinarith only [hq1,hA,h3,hTE,hsmall,hB]

theorem bivalent_sextic_medium_fifth_third (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 1‖+‖P.coeff 2‖/7) :
    ‖P.coeff 3‖ ≤ 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
  by_cases h1 : P.coeff 1 = 0
  · obtain ⟨Q,hQ⟩ := (Polynomial.X_pow_dvd_iff).2 (show ∀ j < 2, P.coeff j = 0 by
      intro j hj
      interval_cases j
      · exact h0
      · exact h1)
    have hf : P-C 0 = (X^2-C 0)*Q := by simpa using hQ
    exact sextic_medium_fifth_pair_third P Q hv (sextic_pair_quotient_degree P Q hd 0 0 hf)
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
      exact sextic_medium_fifth_pair_third P Q hv (sextic_pair_quotient_degree P Q hd (P.eval s) t hQ)
        (P.eval s) t ht.le hQ hsmall
    · linarith only [le_of_not_gt hlarge,hsmall,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

theorem bivalent_sextic_medium_fifth_goodman_third (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 1‖+‖P.coeff 2‖/7) :
    ‖P.coeff 3‖ ≤ bound 2 3 P.coeff := by
  have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [he]
  exact bivalent_sextic_medium_fifth_third P hd h0 hv hsmall

/-- The medium-fifth region and the balanced fourth row together cover
    all coefficients. -/
theorem bivalent_sextic_medium_fifth_balanced_goodman (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hsmall : ‖P.coeff 5‖ ≤ ‖P.coeff 1‖+‖P.coeff 2‖/7)
    (hb : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h3 : n = 3
  · subst n
    exact bivalent_sextic_medium_fifth_goodman_third P hd h0 hv hsmall
  · by_cases h4 : n = 4
    · subst n
      exact bivalent_sextic_fourth_pair_region P hd h0 hv hb
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
