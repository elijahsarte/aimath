module

public import Goodman.Global.SexticThirdSquaredPhase

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- The reverse triangle inequality strengthens the coupled radius ceiling.
    The uniform squared bound is attained only as a limiting scalar threshold. -/
theorem reciprocal_third_sharp_radius_scalar (s r t : ℝ)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hr : 0 ≤ r)
    (hsq : 8 < s^2) (htri : r*s-1 ≤ t)
    (hbad : (32+s^2)*r+(32-3*s)*t < 5*s) :
    r*(32+32*s-2*s^2) < 32+2*s ∧ 8*r^2 < 1 := by
  have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ 32-3*s by linarith only [hs4])
  have hupper : r*(32+32*s-2*s^2) < 32+2*s := by nlinarith only [hmul,hbad]
  refine ⟨hupper,?_⟩
  let a : ℝ := Real.sqrt 8
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = 8 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have has : a ≤ s := by
    by_contra h
    have hh : s < a := lt_of_not_ge h
    have hpos : 0 < a+s := by linarith only [hh,hs]
    nlinarith only [mul_pos (sub_pos.mpr hh) hpos,ha2,hsq]
  have ha4 : a ≤ 4 := has.trans hs4
  have hfac := mul_nonneg (sub_nonneg.mpr has) (show 0 ≤ 32-2*s-4*a by linarith only [hs4,ha4])
  have hden : a*(32+2*s) ≤ 32+32*s-2*s^2 := by nlinarith only [hfac,ha2]
  have hcross := mul_le_mul_of_nonneg_left hden hr
  have hprod : r*a < 1 := by
    by_contra h
    have hh : 1 ≤ r*a := le_of_not_gt h
    have hp := mul_le_mul_of_nonneg_right hh (show 0 ≤ 32+2*s by linarith only [hs])
    nlinarith only [hp,hcross,hupper]
  have hp : 0 < 1+r*a := by linarith only [mul_nonneg hr ha]
  have hsq' := mul_pos (sub_pos.mpr hprod) hp
  have hh := congrArg (fun x : ℝ => r^2*x) ha2
  change r^2*a^2 = r^2*8 at hh
  nlinarith only [hsq',hh]

/-- The squared radius ceiling and moment-dependent radius bound for complex factors. -/
theorem reciprocal_third_counterexample_sharp_radius (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 6*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    r*(32+32*S-2*S^2) < 32+2*S ∧ 8*r^2 < 1 := by
  let s : ℂ := a+b+c+d
  have hs4 : ‖s‖ ≤ 4 := by
    dsimp only [s]
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have h := reciprocal_third_counterexample_tradeoff a b c d u ha hb hc hd hbad
  change 2*(4-‖s‖)*‖1-u*s‖ < ‖u‖*(‖s‖^2-8) ∧
    2*(4-‖s‖) < ‖u‖*(8*‖s‖-‖s‖^2-8) ∧
    (32+‖s‖^2)*‖u‖+(32-3*‖s‖)*‖1-u*s‖ < 5*‖s‖ at h
  have hsq : 8 < ‖s‖^2 := by
    by_contra hbad'
    have hle : ‖s‖^2 ≤ 8 := le_of_not_gt hbad'
    have h1 := mul_nonneg (sub_nonneg.mpr hs4) (norm_nonneg (1-u*s))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg u) (sub_nonpos.mpr hle)
    nlinarith only [h.1,h1,h2]
  have he : (1:ℂ)-(1-u*s) = u*s := by ring
  have ht := norm_sub_le (1:ℂ) (1-u*s)
  rw [he,norm_one,norm_mul] at ht
  exact reciprocal_third_sharp_radius_scalar _ _ _ (norm_nonneg s) hs4 (norm_nonneg u)
    hsq (by linarith only [ht]) h.2.2

/-- Transfer the sharp radius ceiling to normalized polynomial coefficients. -/
theorem sextic_third_counterexample_sharp_radius (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    r*(32+32*S-2*S^2) < 32+2*S ∧ 8*r^2 < 1 := by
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
  exact reciprocal_third_counterexample_sharp_radius a b c d u ha hb hc hd hbad

end Goodman
end
end
