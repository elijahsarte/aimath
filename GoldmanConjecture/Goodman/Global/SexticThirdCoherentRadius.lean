module

public import Goodman.Global.SexticThirdCoherentEnergy

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Eliminate the phase residual while retaining the actual reciprocal energy. -/
theorem sextic_third_counterexample_coherent_radius (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let E := reciprocalCoherentEnergy a b c d
    ‖u‖*(40-4*E+32*S+4*S^2) < 32+8*S := by
  have hm := sextic_third_counterexample_coherent_energy P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hr := sextic_third_counterexample_sharp_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hsq := sextic_third_counterexample_coherent_squared_phase P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have hE : reciprocalCoherentEnergy a b c d ≤ 4 := by
    nlinarith only [reciprocal_coherent_energy_le a b c d,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+‖a‖ by positivity),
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
