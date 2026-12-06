module

public import Goodman.Global.SexticComplementaryCubic
public import Goodman.Global.SexticPhaseRadius

@[expose] public section
noncomputable section
open Polynomial
namespace Goodman

/-- The cubic product is proportional to the actual square budget. -/
theorem complementary_three_product_adaptive (x y z L : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x^2+y^2+z^2 ≤ L) (hL : L ≤ 15/4) : x*y*z ≤ 3*L/8 := by
  have hsum : x+y+z ≤ 27/8 := by
    have hs : (x+y+z)^2 ≤ 3*L := by
      nlinarith only [h,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (show 0 < x+y+z+27/8 by linarith only [hx,hy,hz])
    nlinarith only [hp,hs,hL]
  have hpair : x*y+x*z+y*z ≤ L := by
    nlinarith only [h,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have hprod : 9*x*y*z ≤ (x+y+z)*(x*y+x*z+y*z) := by
    nlinarith only [mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (x-z)),mul_nonneg hz (sq_nonneg (x-y))]
  have hL0 : 0 ≤ L := by nlinarith only [h,sq_nonneg x,sq_nonneg y,sq_nonneg z]
  have hmul := mul_le_mul_of_nonneg_left hpair (show 0 ≤ x+y+z by linarith only [hx,hy,hz])
  have hmul' := mul_le_mul_of_nonneg_right hsum hL0
  linarith only [hprod,hmul,hmul']

/-- Actual dispersion budget, which vanishes at the fully aligned unit configuration. -/
theorem reciprocal_adaptive_dispersion (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 ≤ 16-‖a+b+c+d‖^2 := by
  rw [four_reciprocal_dispersion_identity]
  have hsq (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖x‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1+‖x‖ by positivity)]
  linarith only [hsq a ha,hsq b hb,hsq c hc,hsq d hd]

/-- Phase-sensitive fourth-row approximation with the actual dispersion budget. -/
theorem reciprocal_fourth_expression_adaptive_bound (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖(a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16)‖ ≤
      (16-‖a+b+c+d‖^2)/16*‖(a+b+c+d)*u-2‖+3*(16-‖a+b+c+d‖^2)/64*‖u‖ := by
  let L : ℝ := 16-‖a+b+c+d‖^2
  have hdisp := reciprocal_adaptive_dispersion a b c d ha hb hc hd
  have hL : L ≤ 15/4 := by
    dsimp only [L]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) (show 0 ≤ ‖a+b+c+d‖+7/2 by positivity)]
  have hpart : ‖a+b-c-d‖^2+‖a+c-b-d‖^2+‖a+d-b-c‖^2 ≤ L := by
    rw [reciprocal_complementary_square_sum]
    exact hdisp
  have hprod := complementary_three_product_adaptive ‖a+b-c-d‖ ‖a+c-b-d‖ ‖a+d-b-c‖ L
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hpart hL
  let S : ℂ := (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2
  let v : ℂ := (a+b+c+d)*u-2
  let C : ℂ := (a+b-c-d)*(a+c-b-d)*(a+d-b-c)/8
  have hS : ‖S‖ ≤ L := by
    dsimp only [S]
    have h := reciprocal_six_norm_sum ((a-b)^2) ((a-c)^2) ((a-d)^2) ((b-c)^2) ((b-d)^2) ((c-d)^2)
    simp only [norm_pow] at h
    exact h.trans hdisp
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  have h16 : ‖(16:ℂ)‖ = (16:ℝ) := by norm_num
  have hC : ‖C‖ ≤ 3*L/64 := by
    dsimp only [C]
    simp only [norm_div,norm_mul,h8]
    linarith only [hprod]
  rw [reciprocal_complementary_fourth_identity]
  change ‖v/16*S-u*C‖ ≤ L/16*‖v‖+3*L/64*‖u‖
  have h := norm_sub_le (v/16*S) (u*C)
  simp only [norm_mul,norm_div,h16] at h
  have h1 := mul_le_mul_of_nonneg_left hS (show 0 ≤ ‖v‖/16 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hC (norm_nonneg u)
  linarith only [h,h1,h2]

/-- Scalar exclusion in the moderately concentrated first-moment interval. -/
theorem reciprocal_adaptive_fourth_scalar (s r t : ℝ) (hs : 7/2 ≤ s) (hs' : s ≤ 73/20)
    (hr : 0 ≤ r) (hr' : r ≤ 8/25) (ht : 0 ≤ t) (htri : 1 ≤ r*s+t) :
    1+s^2/4+t+3*(16-s^2)*r/64 ≤ 16*r+10*t := by
  have hsq : s^2 ≤ (73/20)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 73/20+s by linarith only [hs])]
  have hL : 0 ≤ 16-s^2 := by linarith only [hsq]
  have hb := mul_le_mul_of_nonneg_right hr' hL
  have hrt := mul_le_mul_of_nonneg_left hs' hr
  have hg : (320/73 : ℝ) ≤ 16*r+9*t := by
    linarith only [htri,hrt,ht]
  nlinarith only [hb,hsq,hg]

/-- Exclude the fourth-row violation for arbitrary complex reciprocals in the moderate band. -/
theorem reciprocal_moderate_fourth_bound (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) (hs' : ‖a+b+c+d‖ ≤ 73/20) (hu : ‖u‖ ≤ 8/25) :
    ‖(a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)‖ ≤
      16*‖u‖+10*‖1-u*(a+b+c+d)‖ := by
  let s : ℂ := a+b+c+d
  let t : ℝ := ‖1-u*s‖
  let L : ℝ := 16-‖s‖^2
  let F : ℂ := (a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)
  let M : ℂ := s^2*((3/8:ℂ)-u*s/16)
  have hE : ‖F-M‖ ≤ L/16*‖s*u-2‖+3*L/64*‖u‖ :=
    reciprocal_fourth_expression_adaptive_bound a b c d u ha hb hc hd hs
  have htri : 1 ≤ ‖u‖*‖s‖+t := by
    have he : (u*s)+(1-u*s)=1 := by ring
    have h := norm_add_le (u*s) (1-u*s)
    rw [he,norm_one,norm_mul] at h
    exact h
  have hsq : ‖s‖^2 ≤ (73/20)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 73/20+‖s‖ by positivity)]
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [hsq]
  have hv : ‖s*u-2‖ ≤ 1+t := by
    have he : s*u-2 = -(1-u*s)-1 := by ring
    rw [he]
    have h := norm_sub_le (-(1-u*s)) (1:ℂ)
    rw [norm_neg,norm_one] at h
    dsimp only [t]
    linarith only [h]
  have hM : ‖M‖ ≤ ‖s‖^2*(5+t)/16 := by
    have he : M = s^2*(5+(1-u*s))/16 := by dsimp only [M]; ring
    rw [he,norm_div,norm_mul,norm_pow]
    have h5 : ‖(5:ℂ)‖ = (5:ℝ) := by norm_num
    have h16 : ‖(16:ℂ)‖ = (16:ℝ) := by norm_num
    rw [h16]
    have h := norm_add_le (5:ℂ) (1-u*s)
    rw [h5] at h
    have hm := mul_le_mul_of_nonneg_left h (sq_nonneg ‖s‖)
    dsimp only [t]
    linarith only [hm]
  have hF : ‖F‖ ≤ ‖F-M‖+‖M‖ := by
    have he : F-M+M=F := by ring
    have h := norm_add_le (F-M) M
    rwa [he] at h
  have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ L/16 by positivity)
  have hupper : ‖F‖ ≤ 1+‖s‖^2/4+t+3*L/64*‖u‖ := by
    dsimp only [L] at hE hm ⊢
    nlinarith only [hF,hE,hM,hm]
  dsimp only [L] at hupper
  change ‖F‖ ≤ 16*‖u‖+10*t
  calc
    ‖F‖ ≤ 1+‖s‖^2/4+t+3*(16-‖s‖^2)/64*‖u‖ := hupper
    _ = 1+‖s‖^2/4+t+3*(16-‖s‖^2)*‖u‖/64 := by ring
    _ ≤ 16*‖u‖+10*t :=
      reciprocal_adaptive_fourth_scalar ‖s‖ ‖u‖ t hs.le hs' (norm_nonneg _) hu (norm_nonneg _) htri

/-- Actual normalized complex quartic coefficients force the stronger first-moment threshold. -/
theorem sextic_fourth_counterexample_adaptive_moment (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdQ : Q.natDegree = 4) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (h3 : Q.coeff 3 = a*b*c+a*b*d+a*c*d+b*c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) : 73/20 < ‖a+b+c+d‖ := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0]; norm_num
  obtain ⟨_,hr⟩ := sextic_fourth_counterexample_radius_sharp P Q u hf hdQ hE hq hbad
  obtain ⟨_,_,hs,_⟩ := sextic_fourth_counterexample_refined P Q u hf hdQ hE hbad
  rw [h0,h1,norm_one,mul_one] at hs
  by_contra hn
  have hm := reciprocal_moderate_fourth_bound a b c d u ha hb hc hd hs (le_of_not_gt hn) hr.le
  obtain ⟨hp1,hp2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  rw [h0,norm_one,mul_one] at hp1
  rw [h0,h1,norm_one,one_mul,div_one] at hp2
  have hp4 : P.coeff 4 = Q.coeff 2-u*Q.coeff 3 := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (3+1) = _
    have hx : (X*Q).coeff 3 = Q.coeff 2 := coeff_X_mul Q 2
    have hc' : (C u*Q).coeff 3 = u*Q.coeff 3 := by rw [coeff_C_mul]
    have hout : (X*((X-C u)*Q)).coeff (3+1) = ((X-C u)*Q).coeff 3 :=
      coeff_X_mul ((X-C u)*Q) 3
    rw [hout,sub_mul,coeff_sub,hx,hc']
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] at hbad
  rw [hp1,hp2,hp4,h2,h3] at hbad
  linarith only [hbad,hm]

end Goodman
end
end
