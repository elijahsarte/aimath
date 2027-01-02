module

public import Goodman.Global.Batch92Promotion
public import Goodman.Global.SexticThirdEnergySquared

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Squared phase eliminates the residual and improves the radius ceiling at high first moment. -/
theorem third_energy_squared_radius_scalar (s r t E : ℝ)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hE : E ≤ 4) (hsq : 10 < E+s^2)
    (hr : 0 ≤ r) (hr2 : 6*r^2 < 1) (ht : 0 ≤ t)
    (htri : r*s-1 ≤ t)
    (hbad : ((40-4*E+s^2)*r+32*t)^2 < s^2*(40+24*t^2-15*r^2*s^2)) :
    r*(40-4*E+32*s+4*s^2) < 32+8*s := by
  have hs16 : s^2 ≤ 16 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs4) (show 0 ≤ 4+s by linarith only [hs])]
  have hcoef : 0 ≤ 40-4*E+s^2 := by nlinarith only [hE,sq_nonneg s]
  by_cases hq : r*s ≤ 1
  · have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ 40-4*E+32*s+4*s^2 by nlinarith only [hE,hs,sq_nonneg s])
    by_contra hn
    have hh' := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hs
    nlinarith only [hh,hh',hsq]
  · have hq' : 0 ≤ r*s-1 := by linarith only [lt_of_not_ge hq]
    have hrhalf : r < 1/2 := by
      by_contra hn
      have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (show 0 ≤ r+1/2 by positivity)
      nlinarith only [hh,hr2]
    have hqs : r*s ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_right hrhalf.le hs
      linarith only [hh,hs4]
    have hc : 0 ≤ 1024-24*s^2 := by linarith only [hs16]
    have hdiff := mul_nonneg (sub_nonneg.mpr htri)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hcoef) hr) (mul_nonneg hc (add_nonneg ht hq')))
    have hh : ((40-4*E+s^2)*r+32*(r*s-1))^2 < (s*(8-3*r*s))^2 := by
      nlinarith only [hbad,hdiff]
    have hR : 0 ≤ s*(8-3*r*s) := mul_nonneg hs (by linarith only [hqs])
    by_contra hn
    have hge : s*(8-3*r*s) ≤ (40-4*E+s^2)*r+32*(r*s-1) := by
      nlinarith only [le_of_not_gt hn]
    have hsum : 0 ≤ (40-4*E+s^2)*r+32*(r*s-1)+s*(8-3*r*s) :=
      add_nonneg (add_nonneg (mul_nonneg hcoef hr) (mul_nonneg (by norm_num) hq')) hR
    have hprod := mul_nonneg (sub_nonneg.mpr hge) hsum
    nlinarith only [hh,hprod]

/-- Eliminate the phase residual while retaining the actual reciprocal energy. -/
theorem sextic_third_counterexample_energy_radius (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let E := ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2
    ‖u‖*(40-4*E+32*S+4*S^2) < 32+8*S := by
  have hm := sextic_third_counterexample_energy P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hr := sextic_third_counterexample_sharp_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hsq := sextic_third_counterexample_energy_squared_phase P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have hE : ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+‖a‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+‖b‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1+‖c‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1+‖d‖ by positivity)]
  have he : (1:ℂ)-(1-u*(a+b+c+d)) = u*(a+b+c+d) := by ring
  have htri := norm_sub_le (1:ℂ) (1-u*(a+b+c+d))
  rw [he,norm_one,norm_mul] at htri
  exact third_energy_squared_radius_scalar _ _ _ _ (norm_nonneg _) hs4 hE hm
    (norm_nonneg _) hr.2 (norm_nonneg _) (by linarith only [htri]) hsq

end Goodman
end
end
