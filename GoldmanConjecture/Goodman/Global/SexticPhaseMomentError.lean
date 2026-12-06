module

public import Goodman.Global.SexticCenteredMoments

@[expose] public section
noncomputable section
namespace Goodman

/-- A complementary pair difference is controlled by the full dispersion. -/
theorem reciprocal_pair_partition_square (a b c d : ℂ) :
    ‖(c+d)-(a+b)‖^2 ≤ ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 := by
  have he : ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 - ‖(c+d)-(a+b)‖^2 = 2*(‖a-b‖^2+‖c-d‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
    ring
  linarith only [he,sq_nonneg ‖a-b‖,sq_nonneg ‖c-d‖]

theorem reciprocal_pair_partition_small (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖(a+b+c+d)‖) : ‖(c+d)-(a+b)‖ ≤ 2 := by
  have h := (reciprocal_pair_partition_square a b c d).trans_lt
    (four_reciprocal_dispersion_bound a b c d ha hb hc hd hs)
  by_contra hn
  have hlt : 2 < ‖(c+d)-(a+b)‖ := lt_of_not_ge hn
  nlinarith only [h,mul_pos (sub_pos.mpr hlt) (show 0 < ‖(c+d)-(a+b)‖+2 by positivity)]

/-- Cancellation-aware bound for each pair multiplier in the fourth expression. -/
theorem reciprocal_phase_pair_multiplier (s u v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖(s*u-2)/16+u*v/24‖ ≤ (1+‖1-u*s‖)/16+‖u‖/12 := by
  have h16 : ‖(16:ℂ)‖ = (16:ℝ) := by norm_num
  have h24 : ‖(24:ℂ)‖ = (24:ℝ) := by norm_num
  have h := norm_add_le ((s*u-2)/16) (u*v/24)
  simp only [norm_div,norm_mul,h16,h24] at h
  have h2 : ‖s*u-2‖ ≤ 1+‖1-u*s‖ := by
    rw [show s*u-2 = -((1:ℂ)+(1-u*s)) by ring,norm_neg]
    simpa only [norm_one] using norm_add_le (1:ℂ) (1-u*s)
  have hm := mul_le_mul_of_nonneg_left hv (norm_nonneg u)
  linarith only [h,h2,hm]

/-- Exact combined pair identity, retaining cancellation between the two moments. -/
theorem reciprocal_phase_moment_identity (a b c d u : ℂ) :
    (a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16) = ((a-b)^2*(((a+b+c+d)*u-2)/16+u*((c+d)-(a+b))/24))+((a-c)^2*(((a+b+c+d)*u-2)/16+u*((b+d)-(a+c))/24))+((a-d)^2*(((a+b+c+d)*u-2)/16+u*((b+c)-(a+d))/24))+((b-c)^2*(((a+b+c+d)*u-2)/16+u*((a+d)-(b+c))/24))+((b-d)^2*(((a+b+c+d)*u-2)/16+u*((a+c)-(b+d))/24))+((c-d)^2*(((a+b+c+d)*u-2)/16+u*((a+b)-(c+d))/24)) := by ring

/-- Improved error bound with explicit dependence on the residual phase. -/
theorem reciprocal_fourth_expression_phase_bound (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖(a+b+c+d)‖) :
    ‖(a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16)‖ <
      (15/64)*(1+‖1-u*(a+b+c+d)‖)+(5/16)*‖u‖ := by
  let M : ℝ := (1+‖1-u*(a+b+c+d)‖)/16+‖u‖/12
  have hM : 0 < M := by dsimp only [M]; positivity
  have ht (x y v w : ℂ) (hv : ‖(v+w)-(x+y)‖ ≤ 2) :
      ‖(x-y)^2*(((a+b+c+d)*u-2)/16+u*((v+w)-(x+y))/24)‖ ≤ ‖x-y‖^2*M := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (reciprocal_phase_pair_multiplier (a+b+c+d) u ((v+w)-(x+y)) hv) (sq_nonneg _)
  have hp (x y v w : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
      (he : ‖x+y+v+w‖ = ‖(a+b+c+d)‖) : ‖(v+w)-(x+y)‖ ≤ 2 := by
    apply reciprocal_pair_partition_small x y v w hx hy hv hw
    rw [he]
    exact hs
  have hp0 : ‖(c+d)-(a+b)‖ ≤ 2 :=
    hp a b c d ha hb hc hd rfl
  have hp1 : ‖(b+d)-(a+c)‖ ≤ 2 :=
    hp a c b d ha hc hb hd (congrArg (fun z : ℂ => ‖z‖) (by ring : a+c+b+d = (a+b+c+d)))
  have hp2 : ‖(b+c)-(a+d)‖ ≤ 2 :=
    hp a d b c ha hd hb hc (congrArg (fun z : ℂ => ‖z‖) (by ring : a+d+b+c = (a+b+c+d)))
  have hp3 : ‖(a+d)-(b+c)‖ ≤ 2 :=
    hp b c a d hb hc ha hd (congrArg (fun z : ℂ => ‖z‖) (by ring : b+c+a+d = (a+b+c+d)))
  have hp4 : ‖(a+c)-(b+d)‖ ≤ 2 :=
    hp b d a c hb hd ha hc (congrArg (fun z : ℂ => ‖z‖) (by ring : b+d+a+c = (a+b+c+d)))
  have hp5 : ‖(a+b)-(c+d)‖ ≤ 2 :=
    hp c d a b hc hd ha hb (congrArg (fun z : ℂ => ‖z‖) (by ring : c+d+a+b = (a+b+c+d)))
  rw [reciprocal_phase_moment_identity]
  have h := reciprocal_six_norm_sum ((a-b)^2*(((a+b+c+d)*u-2)/16+u*((c+d)-(a+b))/24)) ((a-c)^2*(((a+b+c+d)*u-2)/16+u*((b+d)-(a+c))/24)) ((a-d)^2*(((a+b+c+d)*u-2)/16+u*((b+c)-(a+d))/24)) ((b-c)^2*(((a+b+c+d)*u-2)/16+u*((a+d)-(b+c))/24)) ((b-d)^2*(((a+b+c+d)*u-2)/16+u*((a+c)-(b+d))/24)) ((c-d)^2*(((a+b+c+d)*u-2)/16+u*((a+b)-(c+d))/24))
  have hdisp := four_reciprocal_dispersion_bound a b c d ha hb hc hd hs
  have hsum : ‖((a-b)^2*(((a+b+c+d)*u-2)/16+u*((c+d)-(a+b))/24))+((a-c)^2*(((a+b+c+d)*u-2)/16+u*((b+d)-(a+c))/24))+((a-d)^2*(((a+b+c+d)*u-2)/16+u*((b+c)-(a+d))/24))+((b-c)^2*(((a+b+c+d)*u-2)/16+u*((a+d)-(b+c))/24))+((b-d)^2*(((a+b+c+d)*u-2)/16+u*((a+c)-(b+d))/24))+((c-d)^2*(((a+b+c+d)*u-2)/16+u*((a+b)-(c+d))/24))‖ ≤ (‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2)*M := by
    nlinarith only [h,ht a b c d hp0,ht a c b d hp1,ht a d b c hp2,ht b c a d hp3,ht b d a c hp4,ht c d a b hp5]
  have hlt := mul_lt_mul_of_pos_right hdisp hM
  calc
    _ ≤ (‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2)*M := hsum
    _ < (15/4)*M := hlt
    _ = _ := by dsimp only [M]; ring

end Goodman
end
end
