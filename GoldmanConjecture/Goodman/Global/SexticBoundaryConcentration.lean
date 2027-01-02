module

public import Goodman.Global.SexticReciprocalMoments
public import Goodman.Global.SexticPhase

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The aligned first moment controls the total squared boundary deficits. -/
theorem four_reciprocal_boundary_deficit (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < (a+b+c+d).re) :
    ‖(1:ℂ)-a‖^2+‖(1:ℂ)-b‖^2+‖(1:ℂ)-c‖^2+‖(1:ℂ)-d‖^2 < 1 := by
  have hsq (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
  simp only [Complex.add_re] at hs
  linarith only [hs,hsq a ha,hsq b hb,hsq c hc,hsq d hd,
    complex_one_sub_norm_square a,complex_one_sub_norm_square b,
    complex_one_sub_norm_square c,complex_one_sub_norm_square d]

/-- Four nonnegative lengths with sum of squares below one have product below 1/16. -/
theorem four_small_square_product (x y z w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : x^2+y^2+z^2+w^2 < 1) : x*y*z*w < 1/16 := by
  have hsum : x*y+z*w < 1/2 := by nlinarith only [hs,sq_nonneg (x-y),sq_nonneg (z-w)]
  have hnon : 0 ≤ x*y+z*w := add_nonneg (mul_nonneg hx hy) (mul_nonneg hz hw)
  have hsq : (x*y+z*w)^2 < 1/4 := by
    nlinarith only [mul_pos (sub_pos.mpr hsum) (show 0 < 1/2+(x*y+z*w) by linarith only [hnon])]
  nlinarith only [hsq,sq_nonneg (x*y-z*w)]

/-- An aligned reciprocal first moment yields a small boundary product. -/
theorem four_reciprocal_boundary_product (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < (a+b+c+d).re) :
    ‖((1:ℂ)-a)*(1-b)*(1-c)*(1-d)‖ < 1/16 := by
  simp only [norm_mul]
  exact four_small_square_product _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (four_reciprocal_boundary_deficit a b c d ha hb hc hd hs)

/-- Rotation-invariant boundary-product estimate with an explicitly supplied unit alignment. -/
theorem four_reciprocal_rotated_boundary_product (a b c d e : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (he : ‖e‖ = 1) (halign : (e*(a+b+c+d)).re = ‖a+b+c+d‖)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖((1:ℂ)-e*a)*(1-e*b)*(1-e*c)*(1-e*d)‖ < 1/16 := by
  have hunit (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖e*z‖ ≤ 1 := by simpa only [norm_mul,he,one_mul] using hz
  have heq : e*a+e*b+e*c+e*d = e*(a+b+c+d) := by ring
  apply four_reciprocal_boundary_product (e*a) (e*b) (e*c) (e*d)
    (hunit a ha) (hunit b hb) (hunit c hc) (hunit d hd)
  rw [heq,halign]
  exact hs

/-- The boundary product gives a small quotient value at the aligned point.
The normalized factorization and alignment remain explicit hypotheses. -/
theorem sextic_fourth_aligned_boundary_value (P Q : Polynomial ℂ) (u a b c d e : ℂ)
    (hf : P = X*(X-C u)*Q) (hdeg : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hq : Q.coeff 0 ≠ 0)
    (hcoeff : Q.coeff 1 = (a+b+c+d)*Q.coeff 0)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (he : ‖e‖ = 1) (halign : (e*(a+b+c+d)).re = ‖a+b+c+d‖)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) : ‖Q.eval (-e)‖ < ‖Q.coeff 0‖/16 := by
  obtain ⟨_,_,hm,_⟩ := sextic_fourth_counterexample_refined P Q u hf hdeg hE hbad
  rw [hcoeff,norm_mul] at hm
  have hs := (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hq)).mp hm
  have hprod := four_reciprocal_rotated_boundary_product a b c d e ha hb hc hd he halign hs
  have hval : Q.eval (-e) = Q.coeff 0*(((1:ℂ)-e*a)*(1-e*b)*(1-e*c)*(1-e*d)) := by
    conv_lhs => rw [hfac]
    simp only [eval_mul,eval_add,eval_one,eval_C,eval_X]
    ring
  rw [hval,norm_mul]
  nlinarith only [mul_lt_mul_of_pos_left hprod (norm_pos_iff.mpr hq)]

/-- Explicit unit alignment for a nonzero complex first moment. -/
theorem reciprocal_unit_alignment (s : ℂ) (hs : s ≠ 0) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ (e*s).re = ‖s‖ := by
  have hp : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hs2 : ‖s‖^2 = s.re*s.re+s.im*s.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  let e : ℂ := ⟨s.re/‖s‖,-s.im/‖s‖⟩
  have he2 : ‖e‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (s.re/‖s‖)*(s.re/‖s‖)+(-s.im/‖s‖)*(-s.im/‖s‖) = 1
    field_simp [ne_of_gt hp]
    nlinarith only [hs2]
  have hz : (‖e‖-1)*(‖e‖+1) = 0 := by nlinarith only [he2]
  have he : ‖e‖ = 1 := by
    rcases mul_eq_zero.mp hz with h | h
    · linarith only [h]
    · linarith only [h,norm_nonneg e]
  refine ⟨e,he,?_⟩
  rw [Complex.mul_re]
  change (s.re/‖s‖)*s.re-(-s.im/‖s‖)*s.im = ‖s‖
  field_simp [ne_of_gt hp]
  nlinarith only [hs2]

/-- Existence of a small boundary value without an assumed alignment direction. -/
theorem sextic_fourth_exists_small_boundary_value (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdeg : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hq : Q.coeff 0 ≠ 0)
    (hcoeff : Q.coeff 1 = (a+b+c+d)*Q.coeff 0)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ‖Q.eval (-e)‖ < ‖Q.coeff 0‖/16 := by
  obtain ⟨_,_,hm,_⟩ := sextic_fourth_counterexample_refined P Q u hf hdeg hE hbad
  rw [hcoeff,norm_mul] at hm
  have hs := (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hq)).mp hm
  have hne : a+b+c+d ≠ 0 := by
    intro h
    rw [h,norm_zero] at hs
    norm_num at hs
  obtain ⟨e,he,halign⟩ := reciprocal_unit_alignment (a+b+c+d) hne
  exact ⟨e,he,sextic_fourth_aligned_boundary_value P Q u a b c d e hf hdeg hE hq hcoeff hfac ha hb hc hd he halign hbad⟩

end Goodman
end
end
