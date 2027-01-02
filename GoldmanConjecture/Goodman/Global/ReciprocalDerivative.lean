module

public import Goodman.Global.PairConstraints
public import Goodman.Global.SexticRegion

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Gauss–Lucas in a closed disk: differentiation preserves the root bound. -/
theorem derivative_roots_closed_disk (R : Polynomial ℂ) (hR : 0 < R.degree)
    (h : ∀ z ∈ R.rootSet ℂ, ‖z‖ ≤ 1) {z : ℂ}
    (hz : z ∈ R.derivative.rootSet ℂ) : ‖z‖ ≤ 1 := by
  have hc := rootSet_derivative_subset_convexHull_rootSet hR hz
  obtain ⟨u,hu,hle⟩ := convexHull_exists_dist_ge hc (0 : ℂ)
  rw [dist_zero_right,dist_zero_right] at hle
  exact hle.trans (h u hu)

/-- A quartic exterior polynomial missing its cubic term has a sharper
    second-coefficient bound. Its reversed derivative has a zero at zero,
    so reversing that derivative gives an exterior polynomial of degree two. -/
theorem exterior_quartic_missing_cubic (Q : Polynomial ℂ) (hd : Q.natDegree = 4)
    (h3 : Q.coeff 3 = 0) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) :
    3*‖Q.coeff 1‖ ≤ 8*‖Q.coeff 0‖ ∧ ‖Q.coeff 2‖ ≤ 2*‖Q.coeff 0‖ := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  have h0 : Q.coeff 0 ≠ 0 := by
    intro h
    have he : Q.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,h]
    have hh := hE 0 ((mem_roots hQ).2 he)
    rw [norm_zero] at hh
    norm_num at hh
  let R : Polynomial ℂ := monomial 4 (Q.coeff 0)+monomial 3 (Q.coeff 1)+
    monomial 2 (Q.coeff 2)+C (Q.coeff 4)
  have hR4 : R.coeff 4 = Q.coeff 0 := by
    norm_num [R,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hdR : R.natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [hR4]; exact h0)
    dsimp only [R]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_monomial_le _
        · exact (natDegree_monomial_le _).trans (by decide)
      · exact (natDegree_monomial_le _).trans (by decide)
    · rw [natDegree_C]
      decide
  have hRne : R ≠ 0 := by intro h; simp [h] at hdR
  have hRpos : 0 < R.degree := by
    rw [degree_eq_natDegree hRne,hdR]
    norm_num
  have hRroots : ∀ z ∈ R.rootSet ℂ, ‖z‖ ≤ 1 := by
    intro z hz
    by_contra hn
    have hzn : 1 < ‖z‖ := lt_of_not_ge hn
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hzn)
    have he : R.eval z = 0 := by
      simpa using (Polynomial.mem_rootSet.mp hz).2
    have hrel : Q.eval z⁻¹*z^4 = R.eval z := by
      rw [Polynomial.eval_eq_sum_range,hd]
      simp [Finset.sum_range_succ,R,h3,eval_monomial]
      field_simp [hz0]
    have hzero : Q.eval z⁻¹ = 0 := by
      rw [he] at hrel
      exact (mul_eq_zero.mp hrel).resolve_right (pow_ne_zero _ hz0)
    have hh := hE z⁻¹ ((mem_roots hQ).2 hzero)
    rw [norm_inv] at hh
    rw [inv_eq_one_div] at hh
    have hpos : 0 < ‖z‖ := lt_trans zero_lt_one hzn
    have hle := (le_div_iff₀ hpos).mp hh
    linarith only [hle,hzn]
  let S : Polynomial ℂ := C (4*Q.coeff 0)+monomial 1 (3*Q.coeff 1)+monomial 2 (2*Q.coeff 2)
  have hS0 : S.coeff 0 = 4*Q.coeff 0 := by
    norm_num [S,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hS1 : S.coeff 1 = 3*Q.coeff 1 := by
    norm_num [S,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hS2 : S.coeff 2 = 2*Q.coeff 2 := by
    norm_num [S,coeff_add,coeff_monomial,Finsupp.single_apply]
  have hdS : S.natDegree ≤ 2 := by
    dsimp only [S]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · rw [natDegree_C]
        decide
      · exact (natDegree_monomial_le _).trans (by decide)
    · exact natDegree_monomial_le _
  have hS0ne : S.coeff 0 ≠ 0 := by rw [hS0]; exact mul_ne_zero (by norm_num) h0
  have hSroots : ∀ a ∈ S.roots, 1 ≤ ‖a‖ := by
    intro a ha
    have he : S.eval a = 0 := isRoot_of_mem_roots ha
    have ha0 : a ≠ 0 := by
      intro h
      apply hS0ne
      rw [h,← coeff_zero_eq_eval_zero] at he
      exact he
    have hrel : R.derivative.eval a⁻¹*a^3 = S.eval a := by
      simp [R,S,derivative_add,eval_monomial]
      field_simp [ha0]
      ring
    have hzero : R.derivative.eval a⁻¹ = 0 := by
      rw [he] at hrel
      exact (mul_eq_zero.mp hrel).resolve_right (pow_ne_zero _ ha0)
    have hder : R.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hmem : a⁻¹ ∈ R.derivative.rootSet ℂ := by
      apply Polynomial.mem_rootSet.mpr
      exact ⟨hder,by simpa using hzero⟩
    have hb := derivative_roots_closed_disk R hRpos hRroots hmem
    rw [norm_inv] at hb
    rw [inv_eq_one_div] at hb
    have hle := (div_le_iff₀ (norm_pos_iff.mpr ha0)).mp hb
    linarith only [hle]
  have h1 := exterior_polynomial_coeff S hSroots 1
  have h2 := exterior_polynomial_coeff S hSroots 2
  have hcases : S.natDegree = 0 ∨ S.natDegree = 1 ∨ S.natDegree = 2 := by omega
  have hc1 : (S.natDegree.choose 1 : ℝ) ≤ 2 := by
    rcases hcases with h | h | h
    · rw [h]; norm_num [Nat.choose]
    · rw [h]; norm_num [Nat.choose]
    · rw [h]; norm_num [Nat.choose]
  have hc2 : (S.natDegree.choose 2 : ℝ) ≤ 1 := by
    rcases hcases with h | h | h
    · rw [h]; norm_num [Nat.choose]
    · rw [h]; norm_num [Nat.choose]
    · rw [h]; norm_num [Nat.choose]
  have hb1 := h1.trans (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
  have hb2 := h2.trans (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
  rw [hS0,hS1,norm_mul,norm_mul] at hb1
  rw [hS0,hS2,norm_mul,norm_mul] at hb2
  norm_num at hb1 hb2
  constructor
  · linarith only [hb1]
  · linarith only [hb2]

/-- In a sextic missing a₅, an opposite-pair quotient misses its cubic term.
    Gauss–Lucas therefore improves its small-pair estimate. -/
theorem sextic_missing_fifth_pair_third (P Q : Polynomial ℂ)
    (hv : AtMostValent 2 P.eval) (hd : Q.natDegree = 4) (h5 : P.coeff 5 = 0)
    (w t : ℂ) (ht : ‖t‖ < 1) (hf : P-C w = (X^2-C t)*Q) :
    3*‖P.coeff 3‖ ≤ 6*‖P.coeff 1‖+8*‖P.coeff 2‖ := by
  have hc := opposite_factor_coefficients P Q w t hf
  have hQ5 : Q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ3 : Q.coeff 3 = 0 := by
    have hh := hc.2 3
    rw [h5,hQ5,mul_zero,sub_zero] at hh
    exact hh.symm
  obtain ⟨h1,h2⟩ := exterior_quartic_missing_cubic Q hd hQ3 (opposite_factor_exterior P Q hv w t ht hf)
  have hP3 := hc.2 1
  rw [hQ3,mul_zero,sub_zero] at hP3
  have hP1 := congrArg norm hc.1
  rw [norm_neg,norm_mul] at hP1
  have hP2 := hc.2 0
  change P.coeff 2 = Q.coeff 0-t*Q.coeff 2 at hP2
  have hq0 : Q.coeff 0 = P.coeff 2+t*Q.coeff 2 := by rw [hP2]; ring
  have htri := norm_add_le (P.coeff 2) (t*Q.coeff 2)
  rw [← hq0,norm_mul] at htri
  -- The direct binomial envelope alone does not suffice to cancel q₀.
  -- Use the exact a₁ relation after multiplying the first bound by t.
  have ht2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg t)
  by_cases hsmall : ‖t‖ ≤ 1/2
  · have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-2*‖t‖ by linarith)
    rw [hP3]
    nlinarith only [hh,htri,ht2,hP1]
  · rw [hP3]
    have hh := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ ‖t‖ by linarith) (norm_nonneg (Q.coeff 1))
    nlinarith only [hh,hP1,norm_nonneg (P.coeff 2)]

/-- The opposite-pair quotient of a sextic has degree four. -/
theorem sextic_pair_quotient_degree (P Q : Polynomial ℂ) (hd : P.natDegree = 6)
    (w t : ℂ) (hf : P-C w = (X^2-C t)*Q) : Q.natDegree = 4 := by
  have hP : P-C w ≠ 0 := by
    intro hz
    have hh := congrArg Polynomial.natDegree hz
    rw [natDegree_sub_C,hd,natDegree_zero] at hh
    omega
  have hQ0 : Q ≠ 0 := by
    intro hz
    apply hP
    rw [hf,hz,mul_zero]
  have hdF : (X^2-C t : Polynomial ℂ).natDegree = 2 := by
    rw [natDegree_sub_C,natDegree_X_pow]
  have hF0 : (X^2-C t : Polynomial ℂ) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hdF
    omega
  have hdeg := congrArg Polynomial.natDegree hf
  rw [natDegree_sub_C,hd,natDegree_mul hF0 hQ0,hdF] at hdeg
  omega

/-- For every bivalent sextic with a₅=0, the third coefficient satisfies
    a uniform stronger inequality, without a supplied opposite pair. -/
theorem bivalent_sextic_missing_fifth_third (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h5 : P.coeff 5 = 0) (hv : AtMostValent 2 P.eval) :
    3*‖P.coeff 3‖ ≤ 6*‖P.coeff 1‖+8*‖P.coeff 2‖ := by
  by_cases h1 : P.coeff 1 = 0
  · obtain ⟨Q,hQ⟩ := (Polynomial.X_pow_dvd_iff).2 (show ∀ j < 2, P.coeff j = 0 by
      intro j hj
      interval_cases j
      · exact h0
      · exact h1)
    have hf : P-C 0 = (X^2-C 0)*Q := by simpa using hQ
    exact sextic_missing_fifth_pair_third P Q hv (sextic_pair_quotient_degree P Q hd 0 0 hf)
      h5 0 0 (by simp) hf
  · by_cases hsmall : ‖P.coeff 3‖ ≤ 2*‖P.coeff 1‖
    · linarith only [hsmall,norm_nonneg (P.coeff 2)]
    · have hbig := lt_of_not_ge hsmall
      have h3 : P.coeff 3 ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hbig)
      let t : ℂ := -P.coeff 1/P.coeff 3
      have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
      have ht : ‖t‖ < 1 := by
        dsimp only [t]
        rw [norm_div,norm_neg]
        apply (div_lt_iff₀ (norm_pos_iff.mpr h3)).2
        linarith only [hbig,norm_nonneg (P.coeff 1)]
      have hroot : P.coeff 1+P.coeff 3*t = 0 := by
        have he : P.coeff 3*t = -P.coeff 1 := by
          dsimp only [t]
          rw [mul_comm,div_mul_cancel₀ _ h3]
        rw [he,add_neg_cancel]
      let s : ℂ := t ^ ((2 : ℂ)⁻¹)
      have hs : s^2 = t := Complex.cpow_nat_inv_pow t (by decide : (2 : ℕ) ≠ 0)
      have hs0 : s ≠ 0 := by
        intro hz
        apply ht0
        rw [← hs,hz]
        norm_num
      have he : P.eval s = P.eval (-s) := by
        rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,hd]
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,h5,zero_mul,add_zero]
        rw [← hs] at hroot
        linear_combination (2*s)*hroot
      obtain ⟨Q,hQ⟩ := opposite_pair_factor_exists P s hs0 he
      rw [hs] at hQ
      exact sextic_missing_fifth_pair_third P Q hv
        (sextic_pair_quotient_degree P Q hd (P.eval s) t hQ) h5 (P.eval s) t ht hQ

/-- The sharper missing-fifth row implies Goodman's third-coefficient inequality. -/
theorem bivalent_sextic_missing_fifth_goodman_third (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (h5 : P.coeff 5 = 0) (hv : AtMostValent 2 P.eval) :
    ‖P.coeff 3‖ ≤ bound 2 3 P.coeff := by
  have h := bivalent_sextic_missing_fifth_third P hd h0 h5 hv
  have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [he]
  linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

end Goodman
end
end
