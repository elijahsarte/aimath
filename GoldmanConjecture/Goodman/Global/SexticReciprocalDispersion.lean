module

public import Goodman.Global.SexticPhase

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A four-point Euclidean dispersion identity, valid for arbitrary complex points. -/
theorem four_reciprocal_dispersion_identity (a b c d : ℂ) :
    ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 =
      4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2)-‖a+b+c+d‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im]
  ring

/-- A large first moment forces every reciprocal to have modulus greater than 1/2. -/
theorem four_reciprocal_individual_lower (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    1/2 < ‖a‖ ∧ 1/2 < ‖b‖ ∧ 1/2 < ‖c‖ ∧ 1/2 < ‖d‖ := by
  have h1 := norm_add_le a b
  have h2 := norm_add_le (a+b) c
  have h3 := norm_add_le (a+b+c) d
  exact ⟨by linarith only [h1,h2,h3,hs,hb,hc,hd],
    by linarith only [h1,h2,h3,hs,ha,hc,hd],
    by linarith only [h1,h2,h3,hs,ha,hb,hd],
    by linarith only [h1,h2,h3,hs,ha,hb,hc]⟩

/-- A large first moment forces a small total squared pairwise dispersion. -/
theorem four_reciprocal_dispersion_bound (a b c d : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hs : 7/2 < ‖a+b+c+d‖) :
    ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 < 15/4 := by
  have hsq (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z‖^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1+‖z‖ by positivity)]
  have hsum : (49/4 : ℝ) < ‖a+b+c+d‖^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hs)
      (show 0 < ‖a+b+c+d‖+7/2 by linarith only [hs])]
  rw [four_reciprocal_dispersion_identity]
  nlinarith only [hsq a ha,hsq b hb,hsq c hc,hsq d hd,hsum]

/-- Normalized reciprocal first moment of a fourth-row counterexample.
The coefficient identity is supplied explicitly by the reciprocal factorization. -/
theorem sextic_fourth_reciprocal_dispersion (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdeg : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hq : Q.coeff 0 ≠ 0)
    (hcoeff : Q.coeff 1 = (a+b+c+d)*Q.coeff 0)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    (1/2 < ‖a‖ ∧ 1/2 < ‖b‖ ∧ 1/2 < ‖c‖ ∧ 1/2 < ‖d‖) ∧
    ‖a-b‖^2+‖a-c‖^2+‖a-d‖^2+‖b-c‖^2+‖b-d‖^2+‖c-d‖^2 < 15/4 := by
  obtain ⟨_,_,hm,_⟩ := sextic_fourth_counterexample_refined P Q u hf hdeg hE hbad
  rw [hcoeff,norm_mul] at hm
  have hs := (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hq)).mp hm
  exact ⟨four_reciprocal_individual_lower a b c d ha hb hc hd hs,
    four_reciprocal_dispersion_bound a b c d ha hb hc hd hs⟩

end Goodman
end
end
