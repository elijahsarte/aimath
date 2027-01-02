module

public import Goodman.Global.SexticReciprocalDispersion

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A sharper bound for any selected pair of reciprocal factors. -/
theorem four_reciprocal_pair_gap (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) : ‖a-b‖^2 < 7/4 := by
  have h1 := norm_add_le (a+b) c
  have h2 := norm_add_le (a+b+c) d
  have hp : 3/2 < ‖a+b‖ := by linarith only [hs,h1,h2,hc,hd]
  have hps : (9/4 : ℝ) < ‖a+b‖^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hp) (show 0 < ‖a+b‖+3/2 by linarith only [hp])]
  have hsq (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
  have he : ‖a-b‖^2+‖a+b‖^2 = 2*(‖a‖^2+‖b‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im]
    ring
  linarith only [he,hps,hsq a ha,hsq b hb]

/-- Four numbers in the unit interval have product at least their sum minus three. -/
theorem four_unit_product_lower (a b c d : ℝ)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd1 : d ≤ 1) :
    a+b+c+d-3 ≤ a*b*c*d := by
  have hab : a*b ≤ 1 := by
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha1 hb
      _ ≤ 1 := by simpa only [one_mul] using hb1
  have habc : a*b*c ≤ 1 := by
    calc
      a*b*c ≤ 1*c := mul_le_mul_of_nonneg_right hab hc
      _ ≤ 1 := by simpa only [one_mul] using hc1
  have h1 := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  have h2 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc1)
  have h3 := mul_nonneg (sub_nonneg.mpr habc) (sub_nonneg.mpr hd1)
  nlinarith only [h1,h2,h3]

/-- A large reciprocal first moment forces a large reciprocal product. -/
theorem four_reciprocal_product_gap (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) : 1/2 < ‖a*b*c*d‖ := by
  have h1 := norm_add_le a b
  have h2 := norm_add_le (a+b) c
  have h3 := norm_add_le (a+b+c) d
  have hp := four_unit_product_lower ‖a‖ ‖b‖ ‖c‖ ‖d‖
    ha (norm_nonneg _) hb (norm_nonneg _) hc hd
  simp only [norm_mul]
  linarith only [hs,h1,h2,h3,hp]

/-- The same first moment forces a large second elementary symmetric moment. -/
theorem four_reciprocal_second_gap (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) : 33/8 < ‖a*b+a*c+a*d+b*c+b*d+c*d‖ := by
  let s := a+b+c+d
  let e := a*b+a*c+a*d+b*c+b*d+c*d
  have he : s*s = a*a+b*b+c*c+d*d+(2:ℂ)*e := by
    dsimp only [s,e]
    ring
  have hsq (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z*z‖ ≤ 1 := by
    rw [norm_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
  have hss : (49/4 : ℝ) < ‖s‖^2 := by
    change 7/2 < ‖s‖ at hs
    nlinarith only [mul_pos (sub_pos.mpr hs) (show 0 < ‖s‖+7/2 by linarith only [hs])]
  have h1 := norm_add_le (a*a) (b*b)
  have h2 := norm_add_le (a*a+b*b) (c*c)
  have h3 := norm_add_le (a*a+b*b+c*c) (d*d)
  have h4 := norm_add_le (a*a+b*b+c*c+d*d) ((2:ℂ)*e)
  rw [← he,norm_mul s s,norm_mul (2:ℂ) e] at h4
  have htwo : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [htwo] at h4
  change 33/8 < ‖e‖
  nlinarith only [hss,h1,h2,h3,h4,hsq a ha,hsq b hb,hsq c hc,hsq d hd]

/-- Transfer the reciprocal moment gaps to normalized quotient coefficients.
The three coefficient identities are explicit factorization hypotheses. -/
theorem sextic_fourth_reciprocal_moment_gaps (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdeg : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hq : Q.coeff 0 ≠ 0)
    (hcoeff : Q.coeff 1 = (a+b+c+d)*Q.coeff 0)
    (hcoeff2 : Q.coeff 2 = (a*b+a*c+a*d+b*c+b*d+c*d)*Q.coeff 0)
    (hcoeff4 : Q.coeff 4 = (a*b*c*d)*Q.coeff 0)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    33/8*‖Q.coeff 0‖ < ‖Q.coeff 2‖ ∧ 1/2*‖Q.coeff 0‖ < ‖Q.coeff 4‖ := by
  obtain ⟨_,_,hm,_⟩ := sextic_fourth_counterexample_refined P Q u hf hdeg hE hbad
  rw [hcoeff,norm_mul] at hm
  have hs := (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hq)).mp hm
  constructor
  · rw [hcoeff2,norm_mul]
    exact mul_lt_mul_of_pos_right (four_reciprocal_second_gap a b c d ha hb hc hd hs) (norm_pos_iff.mpr hq)
  · rw [hcoeff4,norm_mul]
    exact mul_lt_mul_of_pos_right (four_reciprocal_product_gap a b c d ha hb hc hd hs) (norm_pos_iff.mpr hq)

end Goodman
end
end
