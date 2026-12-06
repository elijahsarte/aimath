module

public import Goodman.Global.SexticThirdAdaptive

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- The adaptive third-row expression bound without a moment cutoff. -/
theorem reciprocal_third_expression_upper (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    :
    ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ ≤
      ‖a+b+c+d‖*(5+3*‖1-u*(a+b+c+d)‖)/8+‖u‖*(16-‖a+b+c+d‖^2)/8 := by
  let s : ℂ := a+b+c+d
  let E : ℂ := a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*s^2
  let t : ℝ := ‖1-u*s‖
  have hE : ‖E‖ ≤ (16-‖s‖^2)/8 := reciprocal_second_adaptive_bound a b c d ha hb hc hd
  have hnorm : ‖s*(5+3*(1-u*s))/8‖ ≤ ‖s‖*(5+3*t)/8 := by
    have h5 : ‖(5:ℂ)‖ = (5:ℝ) := by norm_num
    have h3 : ‖(3:ℂ)‖ = (3:ℝ) := by norm_num
    have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
    have h := norm_add_le (5:ℂ) (3*(1-u*s))
    rw [h5,norm_mul,h3] at h
    rw [norm_div,norm_mul,h8]
    have hh := mul_le_mul_of_nonneg_left h (norm_nonneg s)
    dsimp only [t]
    linarith only [hh]
  have he : s-u*(a*b+a*c+a*d+b*c+b*d+c*d) = s*(5+3*(1-u*s))/8-u*E := by
    dsimp only [E]
    ring
  change ‖s-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ ≤ ‖s‖*(5+3*t)/8+‖u‖*(16-‖s‖^2)/8
  rw [he]
  have h := norm_sub_le (s*(5+3*(1-u*s))/8) (u*E)
  rw [norm_mul u E] at h
  have hm := mul_le_mul_of_nonneg_left hE (norm_nonneg u)
  nlinarith only [h,hnorm,hm]

/-- A strict third-row violation forces a smaller radius and phase disk. -/
theorem reciprocal_third_phase_scalar (s r t : ℝ)
    (hs4 : s ≤ 4) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hbad : 6*r+4*t < s*(5+3*t)/8+r*(16-s^2)/8) :
    r < 5/12 ∧ t < 1-12*r/5 := by
  have hcoef : 0 ≤ 32-3*s := by linarith only [hs4]
  have ht' := mul_nonneg hcoef ht
  have hprod := mul_nonneg (sub_nonneg.mpr hs4) (show 0 ≤ 8-s by linarith only [hs4])
  have hR : r < 5/12 := by
    by_contra hn
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0 ≤ 32+s^2 by positivity)
    nlinarith only [hbad,ht',hprod,hh]
  have h1 := mul_le_mul_of_nonneg_left (show s+56/5 ≤ 76/5 by linarith only [hs4]) hr
  have h2 := mul_le_mul_of_nonneg_right hR.le (show 0 ≤ (76/5:ℝ) by norm_num)
  have hgap := mul_nonneg (sub_nonneg.mpr hs4) (show 0 ≤ 8-r*(s+56/5) by linarith only [h1,h2])
  refine ⟨hR,?_⟩
  by_contra hn
  have hh := mul_nonneg hcoef (sub_nonneg.mpr (le_of_not_gt hn))
  nlinarith only [hbad,hgap,hh]

/-- Arbitrary complex reciprocal factors inherit the stronger phase restriction. -/
theorem reciprocal_third_counterexample_phase_refined (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 6*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    ‖u‖ < 5/12 ∧ ‖1-u*(a+b+c+d)‖ < 1-12*‖u‖/5 := by
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  exact reciprocal_third_phase_scalar ‖a+b+c+d‖ ‖u‖ ‖1-u*(a+b+c+d)‖
    hs4 (norm_nonneg _) (norm_nonneg _)
    (hbad.trans_le (reciprocal_third_expression_upper a b c d u ha hb hc hd))

/-- Transfer the phase restriction to actual normalized polynomial coefficients. -/
theorem sextic_third_counterexample_phase_refined (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    ‖u‖ < 5/12 ∧ ‖1-u*(a+b+c+d)‖ < 1-12*‖u‖/5 := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0] <;> norm_num
  obtain ⟨hp1,hp2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  rw [h0,norm_one,mul_one] at hp1
  rw [h0,h1,norm_one,one_mul,div_one] at hp2
  have hp3 : P.coeff 3 = Q.coeff 1-u*Q.coeff 2 := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (2+1) = _
    have hx : (X*Q).coeff 2 = Q.coeff 1 := coeff_X_mul Q 1
    have hc' : (C u*Q).coeff 2 = u*Q.coeff 2 := by rw [coeff_C_mul]
    have hout : (X*((X-C u)*Q)).coeff (2+1) = ((X-C u)*Q).coeff 2 := coeff_X_mul ((X-C u)*Q) 2
    rw [hout,sub_mul,coeff_sub,hx,hc']
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] at hbad
  rw [hp1,hp2,hp3,h1,h2] at hbad
  exact reciprocal_third_counterexample_phase_refined a b c d u ha hb hc hd hbad

end Goodman
end
end
