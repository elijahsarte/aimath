module

public import Goodman.Global.SexticThirdPhaseRefined

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Actual squared reciprocal moduli give a sharper centered second moment budget. -/
theorem reciprocal_second_energy_bound (a b c d : ℂ) :
    ‖a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*(a+b+c+d)^2‖ ≤
      (4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2)-‖a+b+c+d‖^2)/8 := by
  rw [reciprocal_second_centered_identity,norm_div,norm_neg]
  have h := reciprocal_six_norm_sum ((a-b)^2) ((a-c)^2) ((a-d)^2) ((b-c)^2) ((b-d)^2) ((c-d)^2)
  simp only [norm_pow] at h
  have hd' := four_reciprocal_dispersion_identity a b c d
  have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
  rw [h8]
  linarith only [h,hd']

/-- The adaptive third-row expression bound without a moment cutoff. -/
theorem reciprocal_third_energy_upper (a b c d u : ℂ)
    :
    ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ ≤
      ‖a+b+c+d‖*(5+3*‖1-u*(a+b+c+d)‖)/8+‖u‖*(4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2)-‖a+b+c+d‖^2)/8 := by
  let s : ℂ := a+b+c+d
  let E : ℂ := a*b+a*c+a*d+b*c+b*d+c*d-(3/8:ℂ)*s^2
  let t : ℝ := ‖1-u*s‖
  have hE : ‖E‖ ≤ (4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2)-‖s‖^2)/8 := reciprocal_second_energy_bound a b c d
  have hnorm : ‖s*(5+3*(1-u*s))/8‖ ≤ ‖s‖*(5+3*t)/8 := by
    have h5 : ‖(5:ℂ)‖ = (5:ℝ) := by norm_num
    have h3 : ‖(3:ℂ)‖ = (3:ℝ) := by norm_num
    have h8 : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
    have h := norm_add_le (5:ℂ) (3*(1-u*s))
    rw [h5,norm_mul,h3] at h
    rw [norm_div,norm_mul,h8]
    have hh := mul_le_mul_of_nonneg_left h (norm_nonneg s)
    dsimp only [t]
    linarith only [hh]
  have he : s-u*(a*b+a*c+a*d+b*c+b*d+c*d) = s*(5+3*(1-u*s))/8-u*E := by
    dsimp only [E]
    ring
  change ‖s-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖ ≤ ‖s‖*(5+3*t)/8+‖u‖*(4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2)-‖s‖^2)/8
  rw [he]
  have h := norm_sub_le (s*(5+3*(1-u*s))/8) (u*E)
  rw [norm_mul u E] at h
  have hm := mul_le_mul_of_nonneg_left hE (norm_nonneg u)
  nlinarith only [h,hnorm,hm]

/-- A violation requires a joint energy and first-moment threshold. -/
theorem reciprocal_third_energy_scalar (s r t E : ℝ)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (htri : 1 ≤ r*s+t)
    (hbad : 5*r+4*t < s*(5+3*t)/8+r*(4*E-s^2)/8) :
    10 < E+s^2 := by
  by_contra hn
  have h1 := mul_nonneg (show 0 ≤ 5*s/8 by positivity) (sub_nonneg.mpr htri)
  have h2 := mul_nonneg hr (show 0 ≤ 10-E-s^2 by linarith only [le_of_not_gt hn])
  have h3 := mul_nonneg ht (sub_nonneg.mpr hs4)
  nlinarith only [hbad,h1,h2,h3]

/-- The exact energy obstruction holds for all four unit-disk reciprocal factors. -/
theorem reciprocal_third_counterexample_energy (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 5*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    10 < ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖a+b+c+d‖^2 := by
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  let s : ℂ := a+b+c+d
  have he : u*s+(1-u*s)=1 := by ring
  have htri := norm_add_le (u*s) (1-u*s)
  rw [he,norm_one,norm_mul] at htri
  exact reciprocal_third_energy_scalar ‖s‖ ‖u‖ ‖1-u*s‖ (‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2)
    (norm_nonneg _) hs4 (norm_nonneg _) (norm_nonneg _) htri
    (hbad.trans_le (reciprocal_third_energy_upper a b c d u))

/-- Transfer the energy obstruction to actual normalized polynomial coefficients. -/
theorem sextic_third_counterexample_energy (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    10 < ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖a+b+c+d‖^2 := by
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
  exact reciprocal_third_counterexample_energy a b c d u ha hb hc hd hbad

end Goodman
end
end
