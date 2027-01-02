module

public import Goodman.Global.SexticThirdEnergy

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- A strict third-row violation forces coupled moment, phase and radius constraints. -/
theorem reciprocal_third_energy_tradeoff_scalar (s r t E : ℝ)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (_hr : 0 ≤ r) (_ht : 0 ≤ t)
    (htri : 1 ≤ r*s+t)
    (hbad : 5*r+4*t < s*(5+3*t)/8+r*(4*E-s^2)/8) :
    2*(4-s)*t < r*(E+s^2-10) ∧ 2*(4-s) < r*(E+8*s-s^2-10) ∧
      (40-4*E+s^2)*r+(32-3*s)*t < 5*s := by
  have h1 := mul_nonneg hs (sub_nonneg.mpr htri)
  have h2 := mul_nonneg (sub_nonneg.mpr hs4) (sub_nonneg.mpr htri)
  have hgap : 2*(4-s)*t < r*(E+s^2-10) := by nlinarith only [hbad,h1]
  refine ⟨hgap,?_,?_⟩
  · nlinarith only [hgap,h2]
  · nlinarith only [hbad]

/-- Coupled constraints on arbitrary complex reciprocal factors. -/
theorem reciprocal_third_counterexample_energy_tradeoff (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 5*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    let s := ‖a+b+c+d‖
    let r := ‖u‖
    let t := ‖1-u*(a+b+c+d)‖
    let E := ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2
    2*(4-s)*t < r*(E+s^2-10) ∧ 2*(4-s) < r*(E+8*s-s^2-10) ∧
      (40-4*E+s^2)*r+(32-3*s)*t < 5*s := by
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have htri : 1 ≤ ‖u‖*‖a+b+c+d‖+‖1-u*(a+b+c+d)‖ := by
    have he : u*(a+b+c+d)+(1-u*(a+b+c+d))=1 := by ring
    have h := norm_add_le (u*(a+b+c+d)) (1-u*(a+b+c+d))
    rw [he,norm_one,norm_mul] at h
    exact h
  exact reciprocal_third_energy_tradeoff_scalar _ _ _ _ (norm_nonneg _) hs4 (norm_nonneg _) (norm_nonneg _) htri
    (hbad.trans_le (reciprocal_third_energy_upper a b c d u))

/-- Transfer the coupled exclusion to actual normalized polynomial coefficients. -/
theorem sextic_third_counterexample_energy_tradeoff (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let s := ‖a+b+c+d‖
    let r := ‖u‖
    let t := ‖1-u*(a+b+c+d)‖
    let E := ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2
    2*(4-s)*t < r*(E+s^2-10) ∧ 2*(4-s) < r*(E+8*s-s^2-10) ∧
      (40-4*E+s^2)*r+(32-3*s)*t < 5*s := by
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
  exact reciprocal_third_counterexample_energy_tradeoff a b c d u ha hb hc hd hbad

end Goodman
end
end
