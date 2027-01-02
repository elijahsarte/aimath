module

public import Goodman.Global.SexticThirdSquaredPhase
public import Goodman.Global.SexticThirdEnergyProjection

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Effective reciprocal energy retaining cancellation in the complex centered second moment. -/
def reciprocalCoherentEnergy (a b c d : ℂ) : ℝ :=
  (‖a+b+c+d‖^2+8*‖a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*(a+b+c+d)^2‖)/4

theorem reciprocal_coherent_energy_le (a b c d : ℂ) :
    reciprocalCoherentEnergy a b c d ≤ ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2 := by
  unfold reciprocalCoherentEnergy
  linarith only [reciprocal_second_energy_bound a b c d]


/-- A strict third-row violation forces a squared, angle-sensitive constraint. -/
theorem reciprocal_third_counterexample_coherent_squared_phase (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 5*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    let T := ‖1-u*(a+b+c+d)‖
    let U := reciprocalCoherentEnergy a b c d
    ((40-4*U+S^2)*r+32*T)^2 < S^2*(40+24*T^2-15*r^2*S^2) := by
  let s : ℂ := a+b+c+d
  let E : ℂ := a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*s^2
  let r : ℝ := ‖u‖
  let T : ℝ := ‖1-u*s‖
  let S : ℝ := ‖s‖
  let U : ℝ := reciprocalCoherentEnergy a b c d
  have hU : U ≤ 4 := by
    have h := reciprocal_coherent_energy_le a b c d
    change U ≤ _ at h
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+‖a‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+‖b‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1+‖c‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1+‖d‖ by positivity)]
  have hE : ‖E‖ ≤ (4*U-S^2)/8 := by
    dsimp only [U,reciprocalCoherentEnergy,S,s,E]
    linarith only
  have he : s-u*(a*b+a*c+a*d+b*c+b*d+c*d) = s*(8-3*(u*s))/8-u*E := by
    dsimp only [E]
    ring
  change 5*r+4*T < ‖s-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ at hbad
  rw [he] at hbad
  have h := norm_sub_le (s*(8-3*(u*s))/8) (u*E)
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  rw [norm_div,norm_mul s,norm_mul u E,h8] at h
  change ‖s*(8-3*(u*s))/8-u*E‖ ≤ S*‖8-3*(u*s)‖/8+r*‖E‖ at h
  have hm := mul_le_mul_of_nonneg_left hE (norm_nonneg u)
  change r*‖E‖ ≤ r*((4*U-S^2)/8) at hm
  have hlt : (40-4*U+S^2)*r+32*T < S*‖8-3*(u*s)‖ := by nlinarith only [hbad,h,hm]
  have hnon : 0 ≤ (40-4*U+S^2)*r+32*T := by
    exact add_nonneg (mul_nonneg (by nlinarith only [hU,sq_nonneg S]) (norm_nonneg u))
      (mul_nonneg (by norm_num) (norm_nonneg (1-u*s)))
  have hpos : 0 < S*‖8-3*(u*s)‖+((40-4*U+S^2)*r+32*T) := by linarith only [hlt,hnon]
  have hsq : ((40-4*U+S^2)*r+32*T)^2 < (S*‖8-3*(u*s)‖)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) hpos]
  have hphase := reciprocal_third_phase_multiplier_square (u*s)
  rw [norm_mul u s] at hphase
  change ‖8-3*(u*s)‖^2 = 40+24*T^2-15*(r*S)^2 at hphase
  rw [mul_pow,hphase] at hsq
  change ((40-4*U+S^2)*r+32*T)^2 < S^2*(40+24*T^2-15*r^2*S^2)
  rw [mul_pow] at hsq
  nlinarith only [hsq]

/-- Transfer the squared restriction to normalized polynomial coefficients. -/
theorem sextic_third_counterexample_coherent_squared_phase (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    let T := ‖1-u*(a+b+c+d)‖
    let U := reciprocalCoherentEnergy a b c d
    ((40-4*U+S^2)*r+32*T)^2 < S^2*(40+24*T^2-15*r^2*S^2) := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0]; norm_num
  obtain ⟨hp1,hp2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  rw [h0,norm_one,mul_one] at hp1
  rw [h0,h1,norm_one,one_mul,div_one] at hp2
  have hp3 : P.coeff 3 = Q.coeff 1-u*Q.coeff 2 := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (2+1) = _
    have hx : (X*Q).coeff 2 = Q.coeff 1 := coeff_X_mul Q 1
    have hc' : (C u*Q).coeff 2 = u*Q.coeff 2 := by rw [coeff_C_mul]
    have hout : (X*((X-C u)*Q)).coeff (2+1) = ((X-C u)*Q).coeff 2 := coeff_X_mul ((X-C u)*Q) 2
    rw [hout,sub_mul,coeff_sub,hx,hc']
  rw [third_row_goodman_bound] at hbad
  rw [hp1,hp2,hp3,h1,h2] at hbad
  exact reciprocal_third_counterexample_coherent_squared_phase a b c d u ha hb hc hd hbad

/-- Retaining the exact centered error yields a stronger necessary moment threshold. -/
theorem reciprocal_third_counterexample_coherent_energy (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 5*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    10 < reciprocalCoherentEnergy a b c d+‖a+b+c+d‖^2 := by
  let s : ℂ := a+b+c+d
  let e : ℂ := a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*s^2
  let U : ℝ := reciprocalCoherentEnergy a b c d
  have hs4 : ‖s‖ ≤ 4 := by
    dsimp only [s]
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have he : s-u*(a*b+a*c+a*d+b*c+b*d+c*d)=s*(5+3*(1-u*s))/8-u*e := by
    dsimp only [e]; ring
  have h5 : ‖(5:ℂ)‖ = (5:ℝ) := by norm_num
  have h3 : ‖(3:ℂ)‖ = (3:ℝ) := by norm_num
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  have h := norm_add_le (5:ℂ) (3*(1-u*s))
  rw [h5,norm_mul,h3] at h
  have hnorm : ‖s*(5+3*(1-u*s))/8‖ ≤ ‖s‖*(5+3*‖1-u*s‖)/8 := by
    rw [norm_div,norm_mul,h8]
    have hh := mul_le_mul_of_nonneg_left h (norm_nonneg s)
    linarith only [hh]
  have htri := norm_add_le (u*s) (1-u*s)
  rw [show u*s+(1-u*s)=1 by ring,norm_one,norm_mul] at htri
  change 5*‖u‖+4*‖1-u*s‖ < ‖s-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ at hbad
  rw [he] at hbad
  have hh := norm_sub_le (s*(5+3*(1-u*s))/8) (u*e)
  rw [norm_mul u e] at hh
  have hE : ‖e‖ = (4*U-‖s‖^2)/8 := by
    dsimp only [U,reciprocalCoherentEnergy,s,e]
    ring
  rw [hE] at hh
  exact reciprocal_third_energy_scalar ‖s‖ ‖u‖ ‖1-u*s‖ U (norm_nonneg _) hs4
    (norm_nonneg _) (norm_nonneg _) htri (by nlinarith only [hbad,hh,hnorm])

theorem sextic_third_counterexample_coherent_energy (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    10 < reciprocalCoherentEnergy a b c d+‖a+b+c+d‖^2 := by
  have hq : Q.coeff 0 ≠ 0 := by rw [h0]; norm_num
  obtain ⟨hp1,hp2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  rw [h0,norm_one,mul_one] at hp1
  rw [h0,h1,norm_one,one_mul,div_one] at hp2
  have hp3 : P.coeff 3 = Q.coeff 1-u*Q.coeff 2 := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (2+1) = _
    have hx : (X*Q).coeff 2 = Q.coeff 1 := coeff_X_mul Q 1
    have hc' : (C u*Q).coeff 2 = u*Q.coeff 2 := by rw [coeff_C_mul]
    have hout : (X*((X-C u)*Q)).coeff (2+1) = ((X-C u)*Q).coeff 2 := coeff_X_mul ((X-C u)*Q) 2
    rw [hout,sub_mul,coeff_sub,hx,hc']
  rw [third_row_goodman_bound] at hbad
  rw [hp1,hp2,hp3,h1,h2] at hbad
  exact reciprocal_third_counterexample_coherent_energy a b c d u ha hb hc hd hbad

end Goodman
end
end
