module

public import Goodman.Global.ZeroFiberSextic

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Newton's second power-sum estimate, without dividing by a constant
    coefficient. The induction keeps repeated exterior roots. -/
theorem exterior_product_second_newton (s : Multiset ℂ) (hE : ∀ a ∈ s, 1 ≤ ‖a‖) :
    ‖2*(exteriorRootProduct s).coeff 0*(exteriorRootProduct s).coeff 2 -
      (exteriorRootProduct s).coeff 1^2‖ ≤ (s.card : ℝ)*‖(exteriorRootProduct s).coeff 0‖^2 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show exteriorRootProduct (0 : Multiset ℂ) = 1 by simp [exteriorRootProduct]]
    have h1 : (1 : Polynomial ℂ).coeff 1 = 0 := by simp [Polynomial.coeff_one]
    have h2 : (1 : Polynomial ℂ).coeff 2 = 0 := by simp [Polynomial.coeff_one]
    rw [h1,h2]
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
    have he : 2*R.coeff 0*R.coeff 2-R.coeff 1^2 =
        a^2*(2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2)-Q.coeff 0^2 := by
      rw [h0,h1,h2]
      ring
    change ‖2*R.coeff 0*R.coeff 2-R.coeff 1^2‖ ≤ ((a ::ₘ s).card : ℝ)*‖R.coeff 0‖^2
    rw [he,h0,norm_neg,norm_mul,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    have htri := norm_sub_le (a^2*(2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2)) (Q.coeff 0^2)
    rw [norm_mul,norm_pow,norm_pow] at htri
    have hprev' : ‖2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2‖ ≤ (s.card : ℝ)*‖Q.coeff 0‖^2 := hprev
    have hscale := mul_le_mul_of_nonneg_left hprev' (sq_nonneg ‖a‖)
    have hsq : (1 : ℝ) ≤ ‖a‖^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ ‖a‖+1 by positivity)]
    have hsq' := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖Q.coeff 0‖)
    nlinarith only [htri,hscale,hsq']

/-- The same inequality for an arbitrary exterior polynomial, including
    its leading scalar. -/
theorem exterior_second_newton (Q : Polynomial ℂ) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) :
    ‖2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2‖ ≤ (Q.natDegree : ℝ)*‖Q.coeff 0‖^2 := by
  let R := exteriorRootProduct Q.roots
  let L := Q.leadingCoeff
  have hc : Q.roots.card = Q.natDegree := by rw [IsAlgClosed.card_roots_eq_natDegree]
  have hf : C L * R = Q := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  have hj (j : ℕ) : Q.coeff j = L*R.coeff j := by
    have he := congrArg (fun S : Polynomial ℂ => S.coeff j) hf
    simpa only [coeff_C_mul] using he.symm
  have he : 2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2 = L^2*(2*R.coeff 0*R.coeff 2-R.coeff 1^2) := by
    rw [hj 0,hj 1,hj 2]
    ring
  have hh := exterior_product_second_newton Q.roots hE
  change ‖2*R.coeff 0*R.coeff 2-R.coeff 1^2‖ ≤ (Q.roots.card : ℝ)*‖R.coeff 0‖^2 at hh
  rw [hc] at hh
  rw [he,hj 0,norm_mul,norm_pow,norm_mul]
  calc
    ‖L‖^2 * ‖2*R.coeff 0*R.coeff 2-R.coeff 1^2‖ ≤
        ‖L‖^2*((Q.natDegree : ℝ)*‖R.coeff 0‖^2) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

/-- A two-coefficient exterior estimate exploiting cancellation in the
    second elementary symmetric sum, rather than bounding it term by term. -/
theorem exterior_second_two_coefficient_bound (Q : Polynomial ℂ) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) :
    2*‖Q.coeff 2‖ ≤ (Q.natDegree : ℝ)*(‖Q.coeff 0‖+‖Q.coeff 1‖) := by
  by_cases h0 : ‖Q.coeff 0‖ = 0
  · have hh := exterior_polynomial_coeff Q hE 2
    rw [h0,mul_zero] at hh
    have hnonneg : 0 ≤ (Q.natDegree : ℝ)*(‖Q.coeff 0‖+‖Q.coeff 1‖) := by positivity
    linarith only [hh,hnonneg]
  · have hpos : 0 < ‖Q.coeff 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 := exterior_polynomial_coeff Q hE 1
    rw [Nat.choose_one_right] at h1
    have hscale := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Q.coeff 1))
    have hh := exterior_second_newton Q hE
    have ht := norm_add_le (2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2) (Q.coeff 1^2)
    rw [sub_add_cancel,norm_mul,norm_mul,norm_pow] at ht
    norm_num at ht
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hpos
    nlinarith only [ht,hh,hscale,hlt]

/-- All sextic Goodman rows when the only interior zero is a simple zero
    at the origin, expressed by an exterior quotient by X. -/
theorem bivalent_sextic_simple_zero_goodman (P R : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (hf : P = X*R)
    (hE : ∀ a ∈ R.roots, 1 ≤ ‖a‖) (n : ℕ) (hn : 2 < n) :
    ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hR : R ≠ 0 := by intro h; apply hP; rw [hf,h,mul_zero]
  have hdR : R.natDegree = 5 := by
    have h := congrArg Polynomial.natDegree hf
    rw [hd,natDegree_mul X_ne_zero hR,natDegree_X] at h
    omega
  have hcoeff (j : ℕ) : P.coeff (j+1) = R.coeff j := by rw [hf,coeff_X_mul]
  by_cases h3 : n = 3
  · subst n
    have hh := exterior_second_two_coefficient_bound R hE
    rw [hdR,← hcoeff 0,← hcoeff 1,← hcoeff 2] at hh
    norm_num at hh
    have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he]
    linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  · by_cases h4 : n = 4
    · subst n
      have hh := simple_zero_exterior_bound P R hf hE 3
      rw [hdR] at hh
      norm_num [Nat.choose] at hh
      have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [he]
      linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
