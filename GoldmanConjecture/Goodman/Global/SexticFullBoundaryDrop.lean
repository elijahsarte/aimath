module

public import Goodman.Global.SexticStrongBoundaryRatio

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- The positive phase cone controls the extra two zero factors. -/
theorem zero_pair_half_ratio_cone (v : ℂ) (hr : 1/7 ≤ ‖v‖) (hx : (5/6:ℝ)*‖v‖ ≤ v.re) :
    2*‖(1:ℂ)+v‖ ≤ (18/5)*‖(↑(1/2 : ℝ):ℂ)+v‖ := by
  have h1 : ‖(1:ℂ)+v‖^2 = 1+2*v.re+‖v‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  have h2 : ‖(↑(1/2 : ℝ):ℂ)+v‖^2 = 1/4+v.re+‖v‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hr2 : (1/7:ℝ)^2 ≤ ‖v‖^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ‖v‖+1/7 by positivity)]
  have hsq : 100*‖(1:ℂ)+v‖^2 ≤ 324*‖(↑(1/2 : ℝ):ℂ)+v‖^2 := by
    nlinarith only [h1,h2,hr,hx,hr2]
  by_contra hbad
  have hlt := lt_of_not_ge hbad
  have hpos : 0 < 2*‖(1:ℂ)+v‖+(18/5)*‖(↑(1/2 : ℝ):ℂ)+v‖ := by
    linarith only [hlt,show 0 ≤ (18/5:ℝ)*‖(↑(1/2 : ℝ):ℂ)+v‖ by positivity]
  nlinarith only [hsq,mul_pos (sub_pos.mpr hlt) hpos]

/-- A unit-aligned complex number with maximal real part is real. -/
theorem unit_alignment_eq_real (e s : ℂ) (he : ‖e‖ = 1) (hs : (e*s).re = ‖s‖) :
    e*s = (↑‖s‖:ℂ) := by
  have hnorm : ‖e*s‖ = ‖s‖ := by rw [norm_mul,he,one_mul]
  have hh : ‖e*s‖^2 = ‖s‖^2 := congrArg (fun x : ℝ => x^2) hnorm
  conv_lhs at hh => rw [Complex.sq_norm,Complex.normSq_apply,hs]
  have hz : (e*s).im^2 = 0 := by linarith only [hh]
  have hh0 : (e*s).im*(e*s).im = 0 := by simpa only [pow_two] using hz
  have hi : (e*s).im = 0 := by
    rcases mul_eq_zero.mp hh0 with h | h
    · exact h
    · exact h
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using hs
  · simpa only [Complex.ofReal_im] using hi

/-- The phase cone on u*s transfers to the aligned interior zero. -/
theorem aligned_zero_phase_cone (u e s : ℂ) (he : ‖e‖ = 1) (hs : (e*s).re = ‖s‖)
    (hs0 : 0 < ‖s‖) (hc : (5/6:ℝ)*‖u*s‖ ≤ (u*s).re) :
    (5/6:ℝ)*‖u/e‖ ≤ (u/e).re := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h,norm_zero] at he
    norm_num at he
  have hmul : (u/e)*e = u := (div_mul_cancel₀ u he0)
  have hprod : u*s = (u/e)*(e*s) := by rw [← mul_assoc,hmul]
  have hh : u*s = (u/e)*(↑‖s‖:ℂ) := hprod.trans (congrArg (fun z : ℂ => (u/e)*z) (unit_alignment_eq_real e s he hs))
  have hre : (u*s).re = (u/e).re*‖s‖ := by
    rw [hh,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hnorm : ‖u*s‖ = ‖u/e‖*‖s‖ := by
    rw [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
  rw [hre,hnorm] at hc
  by_contra hbad
  exact (not_lt_of_ge hc) (by
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hs0
    nlinarith only [hlt])

/-- Transfer the strong quartic ratio through the full complex zero pair. -/
theorem zero_pair_full_boundary_drop (P Q : Polynomial ℂ) (u e v : ℂ)
    (hf : P = X*(X-C u)*Q) (he : ‖e‖ = 1) (hu : u = e*v)
    (hr : 1/7 ≤ ‖v‖) (hx : (5/6:ℝ)*‖v‖ ≤ v.re)
    (hQ : ‖Q.eval (-e)‖ ≤ (196/729)*‖Q.eval (-(↑(1/2 : ℝ):ℂ)*e)‖) :
    ‖P.eval (-e)‖ ≤ (392/405)*‖P.eval (-(↑(1/2 : ℝ):ℂ)*e)‖ := by
  have h1 : P.eval (-e) = e^2*((1:ℂ)+v)*Q.eval (-e) := by
    rw [hf]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    rw [hu]
    ring
  have h2 : P.eval (-(↑(1/2 : ℝ):ℂ)*e) = (↑(1/2 : ℝ):ℂ)*e^2*((↑(1/2 : ℝ):ℂ)+v)*Q.eval (-(↑(1/2 : ℝ):ℂ)*e) := by
    rw [hf]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    rw [hu]
    ring
  rw [h1,h2]
  simp only [norm_mul,norm_pow,he,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have hv := zero_pair_half_ratio_cone v hr hx
  have hm := mul_le_mul hQ hv (by positivity : 0 ≤ 2*‖(1:ℂ)+v‖) (by positivity : 0 ≤ (196/729:ℝ)*‖Q.eval (-(↑(1/2 : ℝ):ℂ)*e)‖)
  nlinarith only [hm]

/-- A normalized fourth-row violation forces a full-polynomial radial norm drop. -/
theorem sextic_fourth_counterexample_full_boundary_drop (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdQ : Q.natDegree = 4) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (h3 : Q.coeff 3 = a*b*c+a*b*d+a*c*d+b*c*d)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ (e*(a+b+c+d)).re = ‖a+b+c+d‖ ∧
      ‖P.eval (-e)‖ ≤ (392/405)*‖P.eval (-(↑(1/2 : ℝ):ℂ)*e)‖ := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0]; norm_num
  obtain ⟨hr,_⟩ := sextic_fourth_counterexample_radius_sharp P Q u hf hdQ hE hq hbad
  have hs := sextic_fourth_counterexample_adaptive_moment P Q u a b c d hf hdQ hE h0 h1 h2 h3 ha hb hc hd hbad
  have hmax : ‖Q.coeff 1‖ ≤ 4*‖Q.coeff 0‖ := by
    rw [h0,h1,norm_one,mul_one]
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have hcone := sextic_fourth_counterexample_cone P Q u hf hdQ hE hq hmax hbad
  rw [h0,h1,div_one] at hcone
  obtain ⟨e,he,halign,hQ⟩ := sextic_fourth_counterexample_strong_boundary_ratio P Q u a b c d hf hdQ hE h0 h1 h2 h3 hfac ha hb hc hd hbad
  have he0 : e ≠ 0 := by
    intro h
    rw [h,norm_zero] at he
    norm_num at he
  have huv : u = e*(u/e) := by rw [mul_comm,div_mul_cancel₀ u he0]
  have hvr : 1/7 ≤ ‖u/e‖ := by rw [norm_div,he,div_one]; exact hr.le
  have hvx := aligned_zero_phase_cone u e (a+b+c+d) he halign (by linarith only [hs]) hcone.le
  exact ⟨e,he,halign,zero_pair_full_boundary_drop P Q u e (u/e) hf he huv hvr hvx hQ⟩

end Goodman
end
end
