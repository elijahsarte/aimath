module

public import Goodman.Global.ExteriorThirdNewton

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The homogeneous fourth reciprocal power sum. -/
def exteriorNewtonFour (Q : Polynomial ℂ) : ℂ :=
  4*Q.coeff 0^3*Q.coeff 4-4*Q.coeff 0^2*Q.coeff 1*Q.coeff 3-2*Q.coeff 0^2*Q.coeff 2^2+4*Q.coeff 0*Q.coeff 1^2*Q.coeff 2-Q.coeff 1^4

/-- Multiplication by an exterior linear factor preserves a fourth
    power-sum bound, including repeated roots. -/
theorem exterior_product_fourth_newton (s : Multiset ℂ) (hE : ∀ a ∈ s, 1 ≤ ‖a‖) :
    ‖exteriorNewtonFour (exteriorRootProduct s)‖ ≤
      (s.card : ℝ)*‖(exteriorRootProduct s).coeff 0‖^4 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show exteriorRootProduct (0 : Multiset ℂ) = 1 by simp [exteriorRootProduct]]
    have h1 : (1 : Polynomial ℂ).coeff 1 = 0 := by simp [Polynomial.coeff_one]
    have h2 : (1 : Polynomial ℂ).coeff 2 = 0 := by simp [Polynomial.coeff_one]
    have h3 : (1 : Polynomial ℂ).coeff 3 = 0 := by simp [Polynomial.coeff_one]
    have h4 : (1 : Polynomial ℂ).coeff 4 = 0 := by simp [Polynomial.coeff_one]
    unfold exteriorNewtonFour
    rw [h1,h2,h3,h4]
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
    have h4 : R.coeff 4 = Q.coeff 3-Q.coeff 4*a := by
      rw [hstep,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
    have he : exteriorNewtonFour R = a^4*exteriorNewtonFour Q-Q.coeff 0^4 := by
      unfold exteriorNewtonFour
      rw [h0,h1,h2,h3,h4]
      ring
    change ‖exteriorNewtonFour R‖ ≤ ((a ::ₘ s).card : ℝ)*‖R.coeff 0‖^4
    rw [he,h0,norm_neg,norm_mul,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    have htri := norm_sub_le (a^4*exteriorNewtonFour Q) (Q.coeff 0^4)
    rw [norm_mul,norm_pow,norm_pow] at htri
    have hprev' : ‖exteriorNewtonFour Q‖ ≤ (s.card : ℝ)*‖Q.coeff 0‖^4 := hprev
    have hscale := mul_le_mul_of_nonneg_left hprev' (show 0 ≤ ‖a‖^4 by positivity)
    have hcube : (1 : ℝ) ≤ ‖a‖^4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ ‖a‖^3+‖a‖^2+‖a‖+1 by positivity)]
    have hcube' := mul_le_mul_of_nonneg_right hcube (show 0 ≤ ‖Q.coeff 0‖^4 by positivity)
    nlinarith only [htri,hscale,hcube']

/-- Fourth reciprocal power sum for arbitrary exterior polynomials. -/
theorem exterior_fourth_newton (Q : Polynomial ℂ) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) :
    ‖exteriorNewtonFour Q‖ ≤ (Q.natDegree : ℝ)*‖Q.coeff 0‖^4 := by
  let R := exteriorRootProduct Q.roots
  let L := Q.leadingCoeff
  have hc : Q.roots.card = Q.natDegree := by rw [IsAlgClosed.card_roots_eq_natDegree]
  have hf : C L * R = Q := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  have hj (j : ℕ) : Q.coeff j = L*R.coeff j := by
    have he := congrArg (fun S : Polynomial ℂ => S.coeff j) hf
    simpa only [coeff_C_mul] using he.symm
  have he : exteriorNewtonFour Q = L^4*exteriorNewtonFour R := by
    unfold exteriorNewtonFour
    rw [hj 0,hj 1,hj 2,hj 3,hj 4]
    ring
  have hh := exterior_product_fourth_newton Q.roots hE
  change ‖exteriorNewtonFour R‖ ≤ (Q.roots.card : ℝ)*‖R.coeff 0‖^4 at hh
  rw [hc] at hh
  rw [he,hj 0,norm_mul,norm_pow,norm_mul]
  calc
    ‖L‖^4*‖exteriorNewtonFour R‖ ≤
        ‖L‖^4*((Q.natDegree : ℝ)*‖R.coeff 0‖^4) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Cancellation between the second and third Newton sums controls the
    third exterior coefficient when the first one is moderately small. -/
theorem exterior_third_four_radius_bound (Q : Polynomial ℂ)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hsmall : ‖Q.coeff 1‖ ≤ 4*‖Q.coeff 0‖) :
    6*‖Q.coeff 3‖ ≤ 2*(Q.natDegree : ℝ)*‖Q.coeff 0‖+
      (3*(Q.natDegree : ℝ)+16)*‖Q.coeff 1‖ := by
  by_cases h0 : ‖Q.coeff 0‖ = 0
  · have hh := exterior_polynomial_coeff Q hE 3
    rw [h0,mul_zero] at hh
    have hnonneg : 0 ≤ 2*(Q.natDegree : ℝ)*‖Q.coeff 0‖+
        (3*(Q.natDegree : ℝ)+16)*‖Q.coeff 1‖ := by positivity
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
    have hsquare : ‖Q.coeff 1‖^2 ≤ 16*‖Q.coeff 0‖^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 4*‖Q.coeff 0‖+‖Q.coeff 1‖ by positivity)]
    have hcube := mul_le_mul_of_nonneg_right hsquare (norm_nonneg (Q.coeff 1))
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0 < ‖Q.coeff 0‖^2 by positivity)
    nlinarith only [ht,ht',hscale,hcube,hM,hlt]

/-- A fourth coefficient estimate on the small-first-coefficient region. -/
theorem exterior_fourth_small_first_bound (Q : Polynomial ℂ)
    (hd : Q.natDegree ≤ 8) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hs : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖) : ‖Q.coeff 4‖ ≤ 24*‖Q.coeff 0‖ := by
  let U := ‖Q.coeff 0‖
  let B := ‖Q.coeff 1‖
  let N := 2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2
  let M := exteriorNewtonThree Q
  let K := exteriorNewtonFour Q
  have hU : 0 ≤ U := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  change B ≤ 2*U at hs
  by_cases hz : U = 0
  · have h := exterior_polynomial_coeff Q hE 4
    change ‖Q.coeff 4‖ ≤ (Q.natDegree.choose 4 : ℝ)*U at h
    change ‖Q.coeff 4‖ ≤ 24*U
    rw [hz,mul_zero] at h ⊢
    exact h
  have hu : 0 < U := lt_of_le_of_ne hU (Ne.symm hz)
  have hD : (Q.natDegree : ℝ) ≤ 8 := by exact_mod_cast hd
  have hN : ‖N‖ ≤ 8*U^2 := (exterior_second_newton Q hE).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have hM : ‖M‖ ≤ 8*U^3 := (exterior_third_newton Q hE).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have hK : ‖K‖ ≤ 8*U^4 := (exterior_fourth_newton Q hE).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have he : 24*Q.coeff 0^3*Q.coeff 4 = Q.coeff 1^4+6*Q.coeff 1^2*N+3*N^2+8*Q.coeff 1*M+6*K := by
    dsimp only [N,M,K,exteriorNewtonThree,exteriorNewtonFour]
    ring
  have htri := norm_add_le (Q.coeff 1^4+6*Q.coeff 1^2*N+3*N^2+8*Q.coeff 1*M) (6*K)
  rw [← he] at htri
  have ht1 := norm_add_le (Q.coeff 1^4+6*Q.coeff 1^2*N+3*N^2) (8*Q.coeff 1*M)
  have ht2 := norm_add_le (Q.coeff 1^4+6*Q.coeff 1^2*N) (3*N^2)
  have ht3 := norm_add_le (Q.coeff 1^4) (6*Q.coeff 1^2*N)
  simp only [norm_mul,norm_pow] at htri ht1 ht2 ht3
  norm_num at htri ht1 ht2 ht3
  change 24*U^3*‖Q.coeff 4‖ ≤ _ at htri
  change _ ≤ _ + 8*B*‖M‖ at ht1
  change _ ≤ _ + 3*‖N‖^2 at ht2
  change _ ≤ B^4+6*B^2*‖N‖ at ht3
  have hsq : B^2 ≤ 4*U^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*U+B by positivity)]
  have hp4 : B^4 ≤ 16*U^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 4*U^2+B^2 by positivity)]
  have hBN := mul_le_mul hsq hN (norm_nonneg N) (show 0 ≤ 4*U^2 by positivity)
  have hNN : ‖N‖^2 ≤ 64*U^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ 8*U^2+‖N‖ by positivity)]
  have hBM := mul_le_mul hs hM (norm_nonneg M) (show 0 ≤ 2*U by positivity)
  change ‖Q.coeff 4‖ ≤ 24*U
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0 < U^3 by positivity)
  nlinarith only [htri,ht1,ht2,ht3,hp4,hBN,hNN,hBM,hK,hlt]

/-- All valence-two rows for exterior quotients of degree at most eight. -/
theorem simple_zero_degree_nine_goodman (P Q : Polynomial ℂ) (hd : Q.natDegree ≤ 8)
    (hf : P = X*Q) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hc (j : ℕ) : P.coeff (j+1) = Q.coeff j := by rw [hf,coeff_X_mul]
  have hD : (Q.natDegree : ℝ) ≤ 8 := by exact_mod_cast hd
  have hrow : bound 2 n P.coeff = D 2 1 n*‖P.coeff 1‖+D 2 2 n*‖P.coeff 2‖ := by
    norm_num [bound,Finset.sum_range_succ]
  by_cases h3 : n = 3
  · subst n
    have hh := exterior_second_two_coefficient_bound Q hE
    have hscale := mul_le_mul_of_nonneg_right hD (show 0 ≤ ‖Q.coeff 0‖+‖Q.coeff 1‖ by positivity)
    rw [hrow,hc 0,hc 1,hc 2]
    norm_num [D,Nat.factorial]
    linarith only [hh,hscale,norm_nonneg (Q.coeff 0)]
  by_cases h4 : n = 4
  · subst n
    rw [hrow,hc 0,hc 1,hc 3]
    norm_num [D,Nat.factorial]
    by_cases hs : ‖Q.coeff 1‖ ≤ 4*‖Q.coeff 0‖
    · have hh := exterior_third_four_radius_bound Q hE hs
      have ha := mul_le_mul_of_nonneg_right hD (norm_nonneg (Q.coeff 0))
      have hb := mul_le_mul_of_nonneg_right hD (norm_nonneg (Q.coeff 1))
      nlinarith only [hh,ha,hb,norm_nonneg (Q.coeff 0),norm_nonneg (Q.coeff 1)]
    · have hh := exterior_polynomial_coeff Q hE 3
      have hb : (Q.natDegree.choose 3 : ℝ) ≤ 56 := by
        exact_mod_cast (show Q.natDegree.choose 3 ≤ 56 from (Nat.choose_le_choose 3 hd).trans (by decide))
      have hscale := mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0))
      linarith only [hh,hscale,lt_of_not_ge hs]
  by_cases h5 : n = 5
  · subst n
    rw [hrow,hc 0,hc 1,hc 4]
    norm_num [D,Nat.factorial]
    by_cases hs : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖
    · have hh := exterior_fourth_small_first_bound Q hd hE hs
      linarith only [hh,norm_nonneg (Q.coeff 0),norm_nonneg (Q.coeff 1)]
    · have hh := exterior_polynomial_coeff Q hE 4
      have hb : (Q.natDegree.choose 4 : ℝ) ≤ 70 := by
        exact_mod_cast (show Q.natDegree.choose 4 ≤ 70 from (Nat.choose_le_choose 4 hd).trans (by decide))
      have hscale := mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0))
      linarith only [hh,hscale,lt_of_not_ge hs,norm_nonneg (Q.coeff 0)]
  have heval : P.coeff n = Q.coeff (n-1) := by
    simpa only [show n-1+1 = n by omega] using hc (n-1)
  have hb : (Q.natDegree.choose (n-1) : ℝ) ≤ D 2 1 n := by
    by_cases h6 : n = 6
    · subst n
      have hh : (Q.natDegree.choose 5 : ℝ) ≤ 56 := by
        exact_mod_cast (show Q.natDegree.choose 5 ≤ 56 from (Nat.choose_le_choose 5 hd).trans (by decide))
      have hw : D 2 1 6 = 64 := by norm_num [D,Nat.factorial]
      rw [hw]
      exact hh.trans (by norm_num : (56 : ℝ) ≤ 64)
    · have hh : (Q.natDegree.choose (n-1) : ℝ) ≤ 70 := by
        exact_mod_cast (show Q.natDegree.choose (n-1) ≤ 70 from
          (Nat.choose_le_choose (n-1) hd).trans ((Nat.choose_le_middle (n-1) 8).trans (by decide)))
      have hw := d_target_mono 2 1 7 n (by decide) (by decide) (by decide) (by omega)
      have hw' : D 2 1 7 = 105 := by norm_num [D,Nat.factorial]
      rw [hw'] at hw
      exact hh.trans ((by norm_num : (70 : ℝ) ≤ 105).trans hw)
  have hh := exterior_polynomial_coeff Q hE (n-1)
  have hscale := mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0))
  have hnonneg := mul_nonneg (d_nonneg 2 2 n (by decide) hn) (norm_nonneg (Q.coeff 1))
  rw [hrow,hc 0,hc 1,heval]
  linarith only [hh,hscale,hnonneg]

end Goodman
end
end
