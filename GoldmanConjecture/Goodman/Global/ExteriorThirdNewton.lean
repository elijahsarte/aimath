module

public import Goodman.Global.ExteriorNewton
public import Goodman.Global.NearDegreeComplete

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The homogeneous third reciprocal power sum. -/
def exteriorNewtonThree (Q : Polynomial ℂ) : ℂ :=
  Q.coeff 1^3-3*Q.coeff 0*Q.coeff 1*Q.coeff 2+3*Q.coeff 0^2*Q.coeff 3

/-- Multiplication by an exterior linear factor preserves a third
    power-sum bound, including repeated roots. -/
theorem exterior_product_third_newton (s : Multiset ℂ) (hE : ∀ a ∈ s, 1 ≤ ‖a‖) :
    ‖exteriorNewtonThree (exteriorRootProduct s)‖ ≤
      (s.card : ℝ)*‖(exteriorRootProduct s).coeff 0‖^3 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show exteriorRootProduct (0 : Multiset ℂ) = 1 by simp [exteriorRootProduct]]
    have h1 : (1 : Polynomial ℂ).coeff 1 = 0 := by simp [Polynomial.coeff_one]
    have h2 : (1 : Polynomial ℂ).coeff 2 = 0 := by simp [Polynomial.coeff_one]
    have h3 : (1 : Polynomial ℂ).coeff 3 = 0 := by simp [Polynomial.coeff_one]
    unfold exteriorNewtonThree
    rw [h1,h2,h3]
    simp
  | cons a s ih =>
    have ha := hE a (by simp)
    have hprev := ih (fun b hb => hE b (by simp [hb]))
    let Q := exteriorRootProduct s
    let R := exteriorRootProduct (a ::ₘ s)
    have hstep : R = Q*(X-C a) := by simp [R,Q,exteriorRootProduct,mul_comm]
    have h0 : R.coeff 0 = -(Q.coeff 0*a) := by
      rw [hstep,mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub]
    have h1 : R.coeff 1 = Q.coeff 0-Q.coeff 1*a := by
      rw [hstep,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
    have h2 : R.coeff 2 = Q.coeff 1-Q.coeff 2*a := by
      rw [hstep,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
    have h3 : R.coeff 3 = Q.coeff 2-Q.coeff 3*a := by
      rw [hstep,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
    have he : exteriorNewtonThree R = (-a)^3*exteriorNewtonThree Q+Q.coeff 0^3 := by
      unfold exteriorNewtonThree
      rw [h0,h1,h2,h3]
      ring
    change ‖exteriorNewtonThree R‖ ≤ ((a ::ₘ s).card : ℝ)*‖R.coeff 0‖^3
    rw [he,h0,norm_neg,norm_mul,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    have htri := norm_add_le ((-a)^3*exteriorNewtonThree Q) (Q.coeff 0^3)
    rw [norm_mul,norm_pow,norm_neg,norm_pow] at htri
    have hprev' : ‖exteriorNewtonThree Q‖ ≤ (s.card : ℝ)*‖Q.coeff 0‖^3 := hprev
    have hscale := mul_le_mul_of_nonneg_left hprev' (show 0 ≤ ‖a‖^3 by positivity)
    have hcube : (1 : ℝ) ≤ ‖a‖^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ ‖a‖^2+‖a‖+1 by positivity)]
    have hcube' := mul_le_mul_of_nonneg_right hcube (show 0 ≤ ‖Q.coeff 0‖^3 by positivity)
    nlinarith only [htri,hscale,hcube']

/-- Third reciprocal power sum for arbitrary exterior polynomials. -/
theorem exterior_third_newton (Q : Polynomial ℂ) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) :
    ‖exteriorNewtonThree Q‖ ≤ (Q.natDegree : ℝ)*‖Q.coeff 0‖^3 := by
  let R := exteriorRootProduct Q.roots
  let L := Q.leadingCoeff
  have hc : Q.roots.card = Q.natDegree := by rw [IsAlgClosed.card_roots_eq_natDegree]
  have hf : C L * R = Q := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  have hj (j : ℕ) : Q.coeff j = L*R.coeff j := by
    have he := congrArg (fun S : Polynomial ℂ => S.coeff j) hf
    simpa only [coeff_C_mul] using he.symm
  have he : exteriorNewtonThree Q = L^3*exteriorNewtonThree R := by
    unfold exteriorNewtonThree
    rw [hj 0,hj 1,hj 2,hj 3]
    ring
  have hh := exterior_product_third_newton Q.roots hE
  change ‖exteriorNewtonThree R‖ ≤ (Q.roots.card : ℝ)*‖R.coeff 0‖^3 at hh
  rw [hc] at hh
  rw [he,hj 0,norm_mul,norm_pow,norm_mul]
  calc
    ‖L‖^3*‖exteriorNewtonThree R‖ ≤
        ‖L‖^3*((Q.natDegree : ℝ)*‖R.coeff 0‖^3) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Cancellation between the second and third Newton sums controls the
    third exterior coefficient when the first one is moderately small. -/
theorem exterior_third_two_coefficient_bound (Q : Polynomial ℂ)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hsmall : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖) :
    6*‖Q.coeff 3‖ ≤ 2*(Q.natDegree : ℝ)*‖Q.coeff 0‖+
      (3*(Q.natDegree : ℝ)+4)*‖Q.coeff 1‖ := by
  by_cases h0 : ‖Q.coeff 0‖ = 0
  · have hh := exterior_polynomial_coeff Q hE 3
    rw [h0,mul_zero] at hh
    have hnonneg : 0 ≤ 2*(Q.natDegree : ℝ)*‖Q.coeff 0‖+
        (3*(Q.natDegree : ℝ)+4)*‖Q.coeff 1‖ := by positivity
    linarith only [hh,hnonneg]
  · have hpos : 0 < ‖Q.coeff 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    let N := 2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2
    have hN : ‖N‖ ≤ (Q.natDegree : ℝ)*‖Q.coeff 0‖^2 := exterior_second_newton Q hE
    have hM := exterior_third_newton Q hE
    have he : 6*Q.coeff 0^2*Q.coeff 3 = 2*exteriorNewtonThree Q+Q.coeff 1^3+3*Q.coeff 1*N := by
      unfold exteriorNewtonThree
      dsimp only [N]
      ring
    have ht := norm_add_le (2*exteriorNewtonThree Q+Q.coeff 1^3) (3*Q.coeff 1*N)
    rw [← he] at ht
    have ht' := norm_add_le (2*exteriorNewtonThree Q) (Q.coeff 1^3)
    simp only [norm_mul,norm_pow] at ht ht'
    norm_num at ht ht'
    have hscale := mul_le_mul_of_nonneg_left hN (show 0 ≤ 3*‖Q.coeff 1‖ by positivity)
    have hsquare : ‖Q.coeff 1‖^2 ≤ 4*‖Q.coeff 0‖^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 2*‖Q.coeff 0‖+‖Q.coeff 1‖ by positivity)]
    have hcube := mul_le_mul_of_nonneg_right hsquare (norm_nonneg (Q.coeff 1))
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0 < ‖Q.coeff 0‖^2 by positivity)
    nlinarith only [ht,ht',hscale,hcube,hM,hlt]

/-- Every Goodman row at valence two through degree eight for a polynomial
    with a simple origin zero and an exterior quotient. In fact the
    exterior quotient hypotheses suffice without assuming bivalence. -/
theorem simple_zero_degree_eight_goodman (P Q : Polynomial ℂ)
    (hd : Q.natDegree ≤ 7) (hf : P = X*Q)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hc (j : ℕ) : P.coeff (j+1) = Q.coeff j := by rw [hf,coeff_X_mul]
  have hD : (Q.natDegree : ℝ) ≤ 7 := by exact_mod_cast hd
  have hrow : bound 2 n P.coeff = D 2 1 n*‖P.coeff 1‖+D 2 2 n*‖P.coeff 2‖ := by
    norm_num [bound,Finset.sum_range_succ]
  by_cases h3 : n = 3
  · subst n
    have hh := exterior_second_two_coefficient_bound Q hE
    have hscale := mul_le_mul_of_nonneg_right hD (show 0 ≤ ‖Q.coeff 0‖+‖Q.coeff 1‖ by positivity)
    rw [hrow,hc 0,hc 1,hc 2]
    norm_num [D,Nat.factorial]
    linarith only [hh,hscale,norm_nonneg (Q.coeff 0),norm_nonneg (Q.coeff 1)]
  · by_cases h4 : n = 4
    · subst n
      rw [hrow,hc 0,hc 1,hc 3]
      norm_num [D,Nat.factorial]
      by_cases hsmall : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖
      · have hh := exterior_third_two_coefficient_bound Q hE hsmall
        have hA := mul_le_mul_of_nonneg_right hD (norm_nonneg (Q.coeff 0))
        have hB := mul_le_mul_of_nonneg_right hD (norm_nonneg (Q.coeff 1))
        nlinarith only [hh,hA,hB,norm_nonneg (Q.coeff 0),norm_nonneg (Q.coeff 1)]
      · have hh := exterior_polynomial_coeff Q hE 3
        have hb : (Q.natDegree.choose 3 : ℝ) ≤ 35 := by
          exact_mod_cast (show Q.natDegree.choose 3 ≤ 35 from (Nat.choose_le_choose 3 hd).trans (by decide))
        have hscale := mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0))
        linarith only [hh,hscale,lt_of_not_ge hsmall,norm_nonneg (Q.coeff 0)]
    · have hn5 : 5 ≤ n := by omega
      have hindex : n-1+1 = n := by omega
      have hb : (Q.natDegree.choose (n-1) : ℝ) ≤ 35 := by
        exact_mod_cast (show Q.natDegree.choose (n-1) ≤ 35 from
          (Nat.choose_le_choose (n-1) hd).trans ((Nat.choose_le_middle (n-1) 7).trans (by decide)))
      have hh := exterior_polynomial_coeff Q hE (n-1)
      have hscale := mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0))
      have hw := d_target_mono 2 1 5 n (by decide) (by decide) (by decide) hn5
      have hw' : (35 : ℝ) ≤ D 2 1 n := by
        have he : D 2 1 5 = 35 := by norm_num [D,Nat.factorial]
        rw [he] at hw
        exact hw
      have hw'' := mul_le_mul_of_nonneg_right hw' (norm_nonneg (Q.coeff 0))
      have hnonneg := mul_nonneg (d_nonneg 2 2 n (by decide) hn) (norm_nonneg (Q.coeff 1))
      have heval : P.coeff n = Q.coeff (n-1) := by
        simpa only [hindex] using hc (n-1)
      rw [hrow,hc 0,hc 1,heval]
      linarith only [hh,hscale,hw'',hnonneg]

end Goodman
end
end
