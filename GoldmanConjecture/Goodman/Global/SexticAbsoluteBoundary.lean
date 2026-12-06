module

public import Goodman.Global.SexticStrongBoundaryRatio

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- A four-variable product bound retaining the squared-deficit budget. -/
theorem four_square_budget_product (x y z w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    x*y*z*w ≤ (x^2+y^2+z^2+w^2)^2/16 := by
  have hxy : x*y ≤ (x^2+y^2)/2 := by nlinarith only [sq_nonneg (x-y)]
  have hzw : z*w ≤ (z^2+w^2)/2 := by nlinarith only [sq_nonneg (z-w)]
  have hprod := mul_le_mul hxy hzw (mul_nonneg hz hw) ((mul_nonneg hx hy).trans hxy)
  nlinarith only [hprod,sq_nonneg (x^2+y^2-(z^2+w^2))]

/-- The stronger first moment gives an absolute boundary product bound. -/
theorem four_reciprocal_boundary_product_strong (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 73/20 ≤ (a+b+c+d).re) :
    ‖((1:ℂ)-a)*(1-b)*(1-c)*(1-d)‖ ≤ 49/1600 := by
  have hf (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(1:ℂ)-z‖^2 ≤ 2*(1-z.re) := by
    have hn : ‖z‖^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
    rw [complex_one_sub_norm_square]
    linarith only [hn]
  simp only [Complex.add_re] at hs
  have hsum : ‖(1:ℂ)-a‖^2+‖(1:ℂ)-b‖^2+‖(1:ℂ)-c‖^2+‖(1:ℂ)-d‖^2 ≤ 7/10 := by
    linarith only [hf a ha,hf b hb,hf c hc,hf d hd,hs]
  have hprod := four_square_budget_product ‖(1:ℂ)-a‖ ‖(1:ℂ)-b‖ ‖(1:ℂ)-c‖ ‖(1:ℂ)-d‖
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hsquare := mul_nonneg (sub_nonneg.mpr hsum)
    (show 0 ≤ (7/10:ℝ)+ (‖(1:ℂ)-a‖^2+‖(1:ℂ)-b‖^2+‖(1:ℂ)-c‖^2+‖(1:ℂ)-d‖^2) by positivity)
  simp only [norm_mul]
  nlinarith only [hprod,hsquare]

/-- Transfer the absolute product estimate to a normalized quartic. -/
theorem quartic_aligned_absolute_boundary (Q : Polynomial ℂ) (a b c d e : ℂ)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (he : ‖e‖ = 1) (hs : 73/20 ≤ (e*(a+b+c+d)).re) :
    ‖Q.eval (-e)‖ ≤ (49/1600)*‖Q.coeff 0‖ := by
  have hunit (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖e*z‖ ≤ 1 := by simpa only [norm_mul,he,one_mul] using hz
  have hsum : 73/20 ≤ (e*a+e*b+e*c+e*d).re := by
    rw [show e*a+e*b+e*c+e*d = e*(a+b+c+d) by ring]
    exact hs
  have h := four_reciprocal_boundary_product_strong (e*a) (e*b) (e*c) (e*d)
    (hunit a ha) (hunit b hb) (hunit c hc) (hunit d hd) hsum
  have h1 : Q.eval (-e) = Q.coeff 0*(((1:ℂ)-e*a)*(1-e*b)*(1-e*c)*(1-e*d)) := by
    conv_lhs => rw [hfac]
    simp only [eval_mul,eval_add,eval_one,eval_C,eval_X]
    ring
  rw [h1]
  simp only [norm_mul] at h ⊢
  have hm := mul_le_mul_of_nonneg_left h (norm_nonneg (Q.coeff 0))
  nlinarith only [hm]

/-- An absolute quartic estimate bounds the full sextic value relative to its first coefficient. -/
theorem zero_pair_absolute_boundary (P Q : Polynomial ℂ) (u e : ℂ)
    (hf : P = X*(X-C u)*Q) (hq : Q.coeff 0 ≠ 0) (he : ‖e‖ = 1)
    (hr : 1/7 ≤ ‖u‖) (hQ : ‖Q.eval (-e)‖ ≤ (49/1600)*‖Q.coeff 0‖) :
    ‖P.eval (-e)‖ ≤ (49/200)*‖P.coeff 1‖ := by
  have h1 := (zero_pair_normalized_low_norms P Q u hf hq).1
  have hp : ‖P.eval (-e)‖ = ‖-e-u‖*‖Q.eval (-e)‖ := by
    rw [hf]
    simp only [eval_mul,eval_sub,eval_X,eval_C,norm_mul,norm_neg,he,one_mul]
  have htri : ‖-e-u‖ ≤ 1+‖u‖ := by
    simpa only [norm_neg,he] using norm_sub_le (-e) u
  have hm := mul_le_mul htri hQ (norm_nonneg _) (show 0 ≤ 1+‖u‖ by positivity)
  have hscalar : (1+‖u‖)*(49/1600:ℝ) ≤ (49/200)*‖u‖ := by linarith only [hr]
  have hh := mul_le_mul_of_nonneg_right hscalar (norm_nonneg (Q.coeff 0))
  rw [hp,h1]
  nlinarith only [hm,hh]

/-- The normalized fourth-row violation forces a small full boundary value. -/
theorem sextic_fourth_counterexample_absolute_boundary (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdQ : Q.natDegree = 4) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (h3 : Q.coeff 3 = a*b*c+a*b*d+a*c*d+b*c*d)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ (e*(a+b+c+d)).re = ‖a+b+c+d‖ ∧
      ‖P.eval (-e)‖ ≤ (49/200)*‖P.coeff 1‖ := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0] <;> norm_num
  obtain ⟨hr,_⟩ := sextic_fourth_counterexample_radius_sharp P Q u hf hdQ hE hq hbad
  have hs := sextic_fourth_counterexample_adaptive_moment P Q u a b c d hf hdQ hE h0 h1 h2 h3 ha hb hc hd hbad
  have hne : a+b+c+d ≠ 0 := by
    intro h
    rw [h,norm_zero] at hs
    linarith only [hs]
  obtain ⟨e,he,halign⟩ := reciprocal_unit_alignment (a+b+c+d) hne
  have hm : 73/20 ≤ (e*(a+b+c+d)).re := by rw [halign]; exact hs.le
  have hQ := quartic_aligned_absolute_boundary Q a b c d e hfac ha hb hc hd he hm
  exact ⟨e,he,halign,zero_pair_absolute_boundary P Q u e hf hq he hr.le hQ⟩

end Goodman
end
end
