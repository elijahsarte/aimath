module

public import Goodman.Global.SexticFourDeficitRatio
public import Goodman.Global.SexticBoundaryConcentration

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The half-radius factor cannot vanish for a closed-unit-disk reciprocal. -/
theorem reciprocal_half_norm_pos (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 < ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*z‖ := by
  have h := norm_add_le ((1:ℂ)-(↑(1/2 : ℝ):ℂ)*z) ((↑(1/2 : ℝ):ℂ)*z)
  rw [show (1:ℂ)-(↑(1/2 : ℝ):ℂ)*z+(↑(1/2 : ℝ):ℂ)*z = 1 by ring,
    norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))] at h
  linarith only [h,hz]

/-- A single complex factor is controlled by its aligned real deficit. -/
theorem reciprocal_half_ratio_square (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(1:ℂ)-z‖^2 / ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*z‖^2 ≤
      (2*(1-z.re))/(1/4+(1-z.re)) := by
  have hr : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hq : ‖z‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
  have h := complex_one_sub_norm_square ((↑(1/2 : ℝ):ℂ)*z)
  have he : ((↑(1/2 : ℝ):ℂ)*z).re = z.re/2 := by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))] at h
  have hhalf : ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*z‖^2 = 1-z.re+‖z‖^2/4 := by
    nlinarith only [h]
  apply (div_le_div_iff₀ (pow_pos (reciprocal_half_norm_pos z hz) 2)
    (show 0 < 1/4+(1-z.re) by linarith only [hr])).2
  rw [complex_one_sub_norm_square,hhalf]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ (1-z.re)/2+1/4 by linarith only [hr])]

/-- Product bound for four arbitrary complex reciprocals in an aligned direction. -/
theorem four_complex_reciprocal_half_ratio (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 ≤ (a+b+c+d).re) :
    ‖((1:ℂ)-a)*(1-b)*(1-c)*(1-d)‖ ≤
      (4/9)*‖((1:ℂ)-(↑(1/2 : ℝ):ℂ)*a)*(1-(↑(1/2 : ℝ):ℂ)*b)*
        (1-(↑(1/2 : ℝ):ℂ)*c)*(1-(↑(1/2 : ℝ):ℂ)*d)‖ := by
  have hδ (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)
  have hsum : ((1-a.re)+(1-b.re))+((1-c.re)+(1-d.re)) ≤ 1/2 := by
    simp only [Complex.add_re] at hs
    linarith only [hs]
  have h := four_reciprocal_deficit_ratio (1-a.re) (1-b.re) (1-c.re) (1-d.re)
    (hδ a ha) (hδ b hb) (hδ c hc) (hδ d hd) hsum
  have hn (z : ℂ) : 0 ≤ ‖(1:ℂ)-z‖^2 / ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*z‖^2 := by positivity
  have hm := real_four_product_mono _ _ _ _ _ _ _ _ (hn a) (hn b) (hn c) (hn d)
    (reciprocal_half_ratio_square a ha) (reciprocal_half_ratio_square b hb)
    (reciprocal_half_ratio_square c hc) (reciprocal_half_ratio_square d hd)
  have hh := hm.trans h
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at hh
  have hp := mul_pos (mul_pos (mul_pos (pow_pos (reciprocal_half_norm_pos a ha) 2)
    (pow_pos (reciprocal_half_norm_pos b hb) 2)) (pow_pos (reciprocal_half_norm_pos c hc) 2))
    (pow_pos (reciprocal_half_norm_pos d hd) 2)
  have hsq := (div_le_iff₀ hp).mp hh
  simp only [norm_mul]
  by_contra hbad
  have hlt := lt_of_not_ge hbad
  have hplus : 0 < ‖(1:ℂ)-a‖*‖(1:ℂ)-b‖*‖(1:ℂ)-c‖*‖(1:ℂ)-d‖ +
      (4/9)*(‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*a‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*b‖*
      ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*c‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*d‖) := by
    have hright : 0 ≤ (4/9:ℝ)*(‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*a‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*b‖*
      ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*c‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*d‖) := by positivity
    linarith only [hlt,hright]
  nlinarith only [hsq,mul_pos (sub_pos.mpr hlt) hplus]

/-- The aligned ratio transfers to actual normalized quartic evaluations. -/
theorem quartic_aligned_half_boundary_ratio (Q : Polynomial ℂ) (a b c d e : ℂ)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (he : ‖e‖ = 1) (hs : 7/2 ≤ (e*(a+b+c+d)).re) :
    ‖Q.eval (-e)‖ ≤ (4/9)*‖Q.eval (-(↑(1/2 : ℝ):ℂ)*e)‖ := by
  have hunit (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖e*z‖ ≤ 1 := by simpa only [norm_mul,he,one_mul] using hz
  have hsum : 7/2 ≤ (e*a+e*b+e*c+e*d).re := by
    rw [show e*a+e*b+e*c+e*d = e*(a+b+c+d) by ring]
    exact hs
  have h := four_complex_reciprocal_half_ratio (e*a) (e*b) (e*c) (e*d)
    (hunit a ha) (hunit b hb) (hunit c hc) (hunit d hd) hsum
  have h1 : Q.eval (-e) = Q.coeff 0*(((1:ℂ)-e*a)*(1-e*b)*(1-e*c)*(1-e*d)) := by
    conv_lhs => rw [hfac]
    simp only [eval_mul,eval_add,eval_one,eval_C,eval_X]
    ring
  have h2 : Q.eval (-(↑(1/2 : ℝ):ℂ)*e) = Q.coeff 0*
      (((1:ℂ)-(↑(1/2 : ℝ):ℂ)*(e*a))*(1-(↑(1/2 : ℝ):ℂ)*(e*b))*
       (1-(↑(1/2 : ℝ):ℂ)*(e*c))*(1-(↑(1/2 : ℝ):ℂ)*(e*d))) := by
    conv_lhs => rw [hfac]
    simp only [eval_mul,eval_add,eval_one,eval_C,eval_X]
    ring
  rw [h1,h2]
  simp only [norm_mul] at h ⊢
  have hm := mul_le_mul_of_nonneg_left h (norm_nonneg (Q.coeff 0))
  nlinarith only [hm]

end Goodman
end
end
