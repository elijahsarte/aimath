module

public import Goodman.Global.SexticReciprocalDispersion

@[expose] public section
noncomputable section
namespace Goodman

/-- Exact deviation of the second symmetric moment from equal reciprocals. -/
theorem reciprocal_second_centered_identity (a b c d : ℂ) :
    a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*(a+b+c+d)^2 = -((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)/8 := by ring

/-- Exact deviation of the third symmetric moment through pair differences. -/
theorem reciprocal_third_centered_identity (a b c d : ℂ) :
    a*b*c+a*b*d+a*c*d+b*c*d-(a+b+c+d)^3/16 = -(((a-b)^2*((a+b+c+d)/48+(c+d)/12))+((a-c)^2*((a+b+c+d)/48+(b+d)/12))+((a-d)^2*((a+b+c+d)/48+(b+c)/12))+((b-c)^2*((a+b+c+d)/48+(a+d)/12))+((b-d)^2*((a+b+c+d)/48+(a+c)/12))+((c-d)^2*((a+b+c+d)/48+(a+b)/12))) := by ring

theorem reciprocal_six_norm_sum (a b c d e f : ℂ) :
    ‖a+b+c+d+e+f‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖ := by
  linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,
    norm_add_le (a+b+c+d) e,norm_add_le (a+b+c+d+e) f]

/-- Concentration forces the second symmetric moment near its equal-factor value. -/
theorem reciprocal_second_centered_bound (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*(a+b+c+d)^2‖ < 15/32 := by
  rw [reciprocal_second_centered_identity,norm_div,norm_neg]
  have h := reciprocal_six_norm_sum ((a-b)^2) ((a-c)^2) ((a-d)^2) ((b-c)^2) ((b-d)^2) ((c-d)^2)
  simp only [norm_pow] at h
  have hdisp := four_reciprocal_dispersion_bound a b c d ha hb hc hd hs
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  rw [h8]
  linarith only [h,hdisp]

theorem reciprocal_centered_pair_multiplier (s x y : ℂ)
    (hs : ‖s‖ ≤ 4) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖s/48+(x+y)/12‖ ≤ 1/4 := by
  have h := norm_add_le (s/48) ((x+y)/12)
  have hxy := norm_add_le x y
  have h48 : ‖(48:ℂ)‖ = (48:ℝ) := by norm_num
  have h12 : ‖(12:ℂ)‖ = (12:ℝ) := by norm_num
  simp only [norm_div,h48,h12] at h
  linarith only [h,hxy,hs,hx,hy]

/-- The third symmetric moment lies within 15/16 of its equal-factor value. -/
theorem reciprocal_third_centered_bound (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖a*b*c+a*b*d+a*c*d+b*c*d-(a+b+c+d)^3/16‖ < 15/16 := by
  rw [reciprocal_third_centered_identity,norm_neg]
  have hsum : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have hterm (x y v w : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖(x-y)^2*((a+b+c+d)/48+(v+w)/12)‖ ≤ (1/4)*‖x-y‖^2 := by
    rw [norm_mul,norm_pow,mul_comm (‖x-y‖^2)]
    exact mul_le_mul_of_nonneg_right (reciprocal_centered_pair_multiplier _ v w hsum hv hw) (sq_nonneg _)
  have h := reciprocal_six_norm_sum ((a-b)^2*((a+b+c+d)/48+(c+d)/12)) ((a-c)^2*((a+b+c+d)/48+(b+d)/12)) ((a-d)^2*((a+b+c+d)/48+(b+c)/12)) ((b-c)^2*((a+b+c+d)/48+(a+d)/12)) ((b-d)^2*((a+b+c+d)/48+(a+c)/12)) ((c-d)^2*((a+b+c+d)/48+(a+b)/12))
  have hdisp := four_reciprocal_dispersion_bound a b c d ha hb hc hd hs
  linarith only [h,hdisp,hterm a b c d hc hd,hterm a c b d hb hd,hterm a d b c hb hc,hterm b c a d ha hd,hterm b d a c ha hc,hterm c d a b ha hb]

/-- Phase-sensitive approximation of the fourth-row normalized expression. -/
theorem reciprocal_fourth_expression_centered (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖(a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16)‖ < 15/32+(15/16)*‖u‖ := by
  let x : ℂ := a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*(a+b+c+d)^2
  let y : ℂ := a*b*c+a*b*d+a*c*d+b*c*d-(a+b+c+d)^3/16
  have he : (a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16) = x-u*y := by
    dsimp only [x,y]
    ring
  rw [he]
  have h2 : ‖x‖ < 15/32 := reciprocal_second_centered_bound a b c d ha hb hc hd hs
  have h3 : ‖y‖ < 15/16 := reciprocal_third_centered_bound a b c d ha hb hc hd hs
  have h := norm_sub_le x (u*y)
  rw [norm_mul] at h
  have hm := mul_le_mul_of_nonneg_left (le_of_lt h3) (norm_nonneg u)
  linarith only [h,h2,hm]

end Goodman
end
end
