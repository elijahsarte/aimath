module

public import Goodman.Global.SexticThirdEnergyRadius

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Actual reciprocal energy tightens the third-row phase disk. -/
theorem third_energy_phase_disk_scalar (s r t E : ℝ)
    (_hs : 0 ≤ s) (hs4 : s ≤ 4) (hr : 0 ≤ r) (hR : 6*r^2 < 1)
    (hE0 : 0 ≤ E) (_hE4 : E ≤ 4)
    (hbad : (40-4*E+s^2)*r+(32-3*s)*t < 5*s) :
    t < 1-(14-E)*r/5 := by
  have hr5 : r < 5/12 := by
    by_contra h
    have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (show 0 ≤ r+5/12 by linarith only [hr])
    nlinarith only [hh,hR]
  have hb : s+4+3*(14-E)/5 ≤ 82/5 := by linarith only [hs4,hE0]
  have h1 := mul_le_mul_of_nonneg_left hb hr
  have h2 := mul_le_mul_of_nonneg_right hr5.le (show 0 ≤ (82:ℝ)/5 by norm_num)
  have hgap := mul_nonneg (sub_nonneg.mpr hs4) (show 0 ≤ 8-r*(s+4+3*(14-E)/5) by linarith only [h1,h2])
  by_contra h
  have ht := mul_nonneg (show 0 ≤ 32-3*s by linarith only [hs4]) (sub_nonneg.mpr (le_of_not_gt h))
  nlinarith only [hgap,ht,hbad]

/-- Convert the phase disk to a real-projection inequality without division. -/
theorem third_energy_phase_projection_scalar (s r t E x : ℝ)
    (ht : 0 ≤ t) (hphase : t < 1-(14-E)*r/5)
    (hsq : t^2 = 1-2*x+r^2*s^2) :
    10*(14-E)*r+(25*s^2-(14-E)^2)*r^2 < 50*x := by
  have hp : 0 < 1-(14-E)*r/5+t := by linarith only [ht,hphase]
  have h := mul_pos (sub_pos.mpr hphase) hp
  nlinarith only [h,hsq]

/-- Polynomial transfer, using the actual Goodman third-row weights. -/
theorem sextic_third_counterexample_energy_projection (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let E := ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2
    ‖1-u*(a+b+c+d)‖ < 1-(14-E)*‖u‖/5 ∧
      10*(14-E)*‖u‖+(25*S^2-(14-E)^2)*‖u‖^2 < 50*(u*(a+b+c+d)).re := by
  have h := sextic_third_counterexample_energy_tradeoff P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hr := sextic_third_counterexample_sharp_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have hE : ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+‖a‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+‖b‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1+‖c‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1+‖d‖ by positivity)]
  have hp := third_energy_phase_disk_scalar _ _ _ _ (norm_nonneg _) hs4 (norm_nonneg u) hr.2 (by positivity) hE h.2.2
  have hsq := complex_one_sub_norm_square (u*(a+b+c+d))
  rw [norm_mul,mul_pow] at hsq
  exact ⟨hp,third_energy_phase_projection_scalar _ _ _ _ _ (norm_nonneg _) hp (by nlinarith only [hsq])⟩

end Goodman
end
end
