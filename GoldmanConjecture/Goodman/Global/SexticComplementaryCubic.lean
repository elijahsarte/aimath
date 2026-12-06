module

public import Goodman.Global.SexticPhaseMomentError

@[expose] public section
noncomputable section
namespace Goodman

/-- Three complementary pair partitions exactly exhaust the dispersion. -/
theorem reciprocal_complementary_square_sum (a b c d : ℂ) :
    ‖a+b-c-d‖^2+‖a+c-b-d‖^2+‖a+d-b-c‖^2 =
      ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

/-- Rational tangent certificate for a cubic product under a square budget. -/
theorem complementary_three_product_bound (x y z : ℝ)
    (hz : 0 ≤ z) (h : x^2+y^2+z^2 ≤ 15/4) : x*y*z ≤ 3/2 := by
  have hxy : 2*x*y ≤ x^2+y^2 := by nlinarith only [sq_nonneg (x-y)]
  have hbudget : x^2+y^2 ≤ 15/4-z^2 := by linarith only [h]
  have hmul := mul_le_mul_of_nonneg_right (hxy.trans hbudget) hz
  have ht := mul_nonneg (sq_nonneg (z-9/8)) (show 0 ≤ z+9/4 by linarith only [hz])
  nlinarith only [hmul,ht,hz]

/-- The centered third symmetric moment factors into three pair partitions. -/
theorem reciprocal_complementary_cubic_identity (a b c d : ℂ) :
    a*b*c+a*b*d+a*c*d+b*c*d-(a+b+c+d)^3/16 +
      (a+b+c+d)*((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)/16 =
      (a+b-c-d)*(a+c-b-d)*(a+d-b-c)/8 := by ring

/-- Keep the exact residual phase and the factored cubic remainder. -/
theorem reciprocal_complementary_fourth_identity (a b c d u : ℂ) :
    (a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16) =
      ((a+b+c+d)*u-2)/16*((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)-u*((a+b-c-d)*(a+c-b-d)*(a+d-b-c)/8) := by ring

/-- A smaller cubic remainder improves the phase-sensitive fourth-row estimate. -/
theorem reciprocal_fourth_expression_complementary_bound (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖(a*b+a*c+a*d+b*c+b*d+c*d)-u*(a*b*c+a*b*d+a*c*d+b*c*d)-(a+b+c+d)^2*((3/8:ℂ)-u*(a+b+c+d)/16)‖ ≤
      (15/64)*‖(a+b+c+d)*u-2‖+(3/16)*‖u‖ := by
  have hdisp := four_reciprocal_dispersion_bound a b c d ha hb hc hd hs
  have hpart : ‖a+b-c-d‖^2+‖a+c-b-d‖^2+‖a+d-b-c‖^2 ≤ 15/4 := by
    rw [reciprocal_complementary_square_sum]
    exact hdisp.le
  have hprod := complementary_three_product_bound ‖a+b-c-d‖ ‖a+c-b-d‖ ‖a+d-b-c‖
    (norm_nonneg _) hpart
  let S : ℂ := (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2
  let v : ℂ := (a+b+c+d)*u-2
  let C : ℂ := (a+b-c-d)*(a+c-b-d)*(a+d-b-c)/8
  have hS : ‖S‖ ≤ 15/4 := by
    dsimp only [S]
    have h := reciprocal_six_norm_sum ((a-b)^2) ((a-c)^2) ((a-d)^2) ((b-c)^2) ((b-d)^2) ((c-d)^2)
    simp only [norm_pow] at h
    exact h.trans hdisp.le
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  have h16 : ‖(16:ℂ)‖ = (16:ℝ) := by norm_num
  have hC : ‖C‖ ≤ 3/16 := by
    dsimp only [C]
    simp only [norm_div,norm_mul,h8]
    linarith only [hprod]
  rw [reciprocal_complementary_fourth_identity]
  change ‖v/16*S-u*C‖ ≤ (15/64)*‖v‖+(3/16)*‖u‖
  have h := norm_sub_le (v/16*S) (u*C)
  simp only [norm_mul,norm_div,h16] at h
  have h1 := mul_le_mul_of_nonneg_left hS (show 0 ≤ ‖v‖/16 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hC (norm_nonneg u)
  linarith only [h,h1,h2]

end Goodman
end
end
