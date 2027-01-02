module

public import Goodman.Global.SexticComplexBoundaryRatio
public import Goodman.Global.SexticAdaptiveDispersion

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- For total reciprocal deficit at most seven twentieths the product of the four
squared-norm ratio majorants is at most (196/729)^2. -/
theorem four_reciprocal_deficit_ratio_strong (x y z w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : (x+y)+(z+w) ≤ 7/20) :
    (2*x)/(1/4+x) * ((2*y)/(1/4+y)) * ((2*z)/(1/4+z)) * ((2*w)/(1/4+w)) ≤ (196/729)^2 := by
  have h := deficit_fraction_four (1/4) x y z w (by norm_num) hx hy hz hw
  rw [show 4*(1/4 : ℝ) = 1 by norm_num] at h
  have hm := deficit_fraction_mono 1 ((x+y)+(z+w)) (7/20) (by norm_num)
    (add_nonneg (add_nonneg hx hy) (add_nonneg hz hw)) hs
  have hn := deficit_fraction_nonneg 1 ((x+y)+(z+w)) (by norm_num)
    (add_nonneg (add_nonneg hx hy) (add_nonneg hz hw))
  have he : deficitFraction 1 (7/20) = 7/27 := by norm_num [deficitFraction]
  rw [he] at hm
  have hsq := mul_le_mul hm hm hn (by norm_num : 0 ≤ (7/27 : ℝ))
  have hsq0 := mul_nonneg hn hn
  have hfour := mul_le_mul hsq hsq hsq0 (by norm_num : 0 ≤ (7/27 : ℝ)*(7/27))
  have hf : deficitFraction 1 ((x+y)+(z+w))^4 ≤ (7/27)^4 := by nlinarith only [hfour]
  calc
    _ = 16*(deficitFraction (1/4) x*deficitFraction (1/4) y*deficitFraction (1/4) z*deficitFraction (1/4) w) := by
      unfold deficitFraction
      ring
    _ ≤ 16*deficitFraction 1 ((x+y)+(z+w))^4 := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ (196/729)^2 := by linarith only [hf]


/-- Product bound for four arbitrary complex reciprocals in an aligned direction. -/
theorem four_complex_reciprocal_half_ratio_strong (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 73/20 ≤ (a+b+c+d).re) :
    ‖((1:ℂ)-a)*(1-b)*(1-c)*(1-d)‖ ≤
      (196/729)*‖((1:ℂ)-(↑(1/2 : ℝ):ℂ)*a)*(1-(↑(1/2 : ℝ):ℂ)*b)*
        (1-(↑(1/2 : ℝ):ℂ)*c)*(1-(↑(1/2 : ℝ):ℂ)*d)‖ := by
  have hδ (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)
  have hsum : ((1-a.re)+(1-b.re))+((1-c.re)+(1-d.re)) ≤ 7/20 := by
    simp only [Complex.add_re] at hs
    linarith only [hs]
  have h := four_reciprocal_deficit_ratio_strong (1-a.re) (1-b.re) (1-c.re) (1-d.re)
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
      (196/729)*(‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*a‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*b‖*
      ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*c‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*d‖) := by
    have hright : 0 ≤ (196/729:ℝ)*(‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*a‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*b‖*
      ‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*c‖*‖(1:ℂ)-(↑(1/2 : ℝ):ℂ)*d‖) := by positivity
    linarith only [hlt,hright]
  nlinarith only [hsq,mul_pos (sub_pos.mpr hlt) hplus]

/-- The aligned ratio transfers to actual normalized quartic evaluations. -/
theorem quartic_aligned_half_boundary_ratio_strong (Q : Polynomial ℂ) (a b c d e : ℂ)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (he : ‖e‖ = 1) (hs : 73/20 ≤ (e*(a+b+c+d)).re) :
    ‖Q.eval (-e)‖ ≤ (196/729)*‖Q.eval (-(↑(1/2 : ℝ):ℂ)*e)‖ := by
  have hunit (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖e*z‖ ≤ 1 := by simpa only [norm_mul,he,one_mul] using hz
  have hsum : 73/20 ≤ (e*a+e*b+e*c+e*d).re := by
    rw [show e*a+e*b+e*c+e*d = e*(a+b+c+d) by ring]
    exact hs
  have h := four_complex_reciprocal_half_ratio_strong (e*a) (e*b) (e*c) (e*d)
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


/-- Any normalized fourth-row violation admits the stronger aligned boundary comparison. -/
theorem sextic_fourth_counterexample_strong_boundary_ratio (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdQ : Q.natDegree = 4) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (h3 : Q.coeff 3 = a*b*c+a*b*d+a*c*d+b*c*d)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ (e*(a+b+c+d)).re = ‖a+b+c+d‖ ∧
      ‖Q.eval (-e)‖ ≤ (196/729)*‖Q.eval (-(↑(1/2 : ℝ):ℂ)*e)‖ := by
  have hs := sextic_fourth_counterexample_adaptive_moment P Q u a b c d hf hdQ hE h0 h1 h2 h3 ha hb hc hd hbad
  have hne : a+b+c+d ≠ 0 := by
    intro h
    rw [h,norm_zero] at hs
    linarith only [hs]
  obtain ⟨e,he,halign⟩ := reciprocal_unit_alignment (a+b+c+d) hne
  have hm : 73/20 ≤ (e*(a+b+c+d)).re := by rw [halign]; exact hs.le
  exact ⟨e,he,halign,quartic_aligned_half_boundary_ratio_strong Q a b c d e hfac ha hb hc hd he hm⟩

end Goodman
end
end
