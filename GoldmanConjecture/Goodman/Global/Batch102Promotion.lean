module

public import Goodman.Global.SexticThirdCoherentRadius
public import Goodman.Global.TargetMomentBridgeUpper

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Retain coherent energy in all three linear tradeoffs. -/
theorem reciprocal_third_counterexample_coherent_tradeoff (a b c d u : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : 5*‖u‖+4*‖1-u*(a+b+c+d)‖ <
      ‖(a+b+c+d)-u*(a*b+a*c+a*d+b*c+b*d+c*d)‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    let T := ‖1-u*(a+b+c+d)‖
    let U := reciprocalCoherentEnergy a b c d
    2*(4-S)*T < r*(U+S^2-10) ∧ 2*(4-S) < r*(U+8*S-S^2-10) ∧
      (40-4*U+S^2)*r+(32-3*S)*T < 5*S := by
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
  exact reciprocal_third_energy_tradeoff_scalar ‖s‖ ‖u‖ ‖1-u*s‖ U (norm_nonneg _) hs4
    (norm_nonneg _) (norm_nonneg _) htri (by nlinarith only [hbad,hh,hnorm])

theorem sextic_third_counterexample_coherent_tradeoff (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    let T := ‖1-u*(a+b+c+d)‖
    let U := reciprocalCoherentEnergy a b c d
    2*(4-S)*T < r*(U+S^2-10) ∧ 2*(4-S) < r*(U+8*S-S^2-10) ∧
      (40-4*U+S^2)*r+(32-3*S)*T < 5*S := by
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
  exact reciprocal_third_counterexample_coherent_tradeoff a b c d u ha hb hc hd hbad

/-- Polynomial transfer, using the actual Goodman third-row weights. -/
theorem sextic_third_counterexample_coherent_projection (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let E := reciprocalCoherentEnergy a b c d
    ‖1-u*(a+b+c+d)‖ < 1-(14-E)*‖u‖/5 ∧
      10*(14-E)*‖u‖+(25*S^2-(14-E)^2)*‖u‖^2 < 50*(u*(a+b+c+d)).re := by
  have h := sextic_third_counterexample_coherent_tradeoff P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hr := sextic_third_counterexample_sharp_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have hE : reciprocalCoherentEnergy a b c d ≤ 4 := by
    nlinarith only [reciprocal_coherent_energy_le a b c d,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+‖a‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+‖b‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1+‖c‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1+‖d‖ by positivity)]
  have hE0 : 0 ≤ reciprocalCoherentEnergy a b c d := by
    unfold reciprocalCoherentEnergy
    positivity
  have hp := third_energy_phase_disk_scalar _ _ _ _ (norm_nonneg _) hs4 (norm_nonneg u) hr.2 hE0 hE h.2.2
  have hsq := complex_one_sub_norm_square (u*(a+b+c+d))
  rw [norm_mul,mul_pow] at hsq
  exact ⟨hp,third_energy_phase_projection_scalar _ _ _ _ _ (norm_nonneg _) hp (by nlinarith only [hsq])⟩

/-- Named full-gate certificate combining coherent moment, phase and radius constraints. -/
theorem sextic_third_batch102_region (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    let T := ‖1-u*(a+b+c+d)‖
    let U := reciprocalCoherentEnergy a b c d
    10 < U+S^2 ∧ 6*r^2 < 1 ∧
      2*(4-S)*T < r*(U+S^2-10) ∧ 2*(4-S) < r*(U+8*S-S^2-10) ∧
      (40-4*U+S^2)*r+(32-3*S)*T < 5*S ∧
      ((40-4*U+S^2)*r+32*T)^2 < S^2*(40+24*T^2-15*r^2*S^2) ∧
      r*(40-4*U+32*S+4*S^2) < 32+8*S ∧
      T < 1-(14-U)*r/5 ∧
      10*(14-U)*r+(25*S^2-(14-U)^2)*r^2 < 50*(u*(a+b+c+d)).re := by
  have hm := sextic_third_counterexample_coherent_energy P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hr := sextic_third_counterexample_sharp_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have ht := sextic_third_counterexample_coherent_tradeoff P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hs := sextic_third_counterexample_coherent_squared_phase P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hc' := sextic_third_counterexample_coherent_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hp := sextic_third_counterexample_coherent_projection P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  exact ⟨hm,hr.2,ht.1,ht.2.1,ht.2.2,hs,hc',hp.1,hp.2⟩

/-- Uniform variance cap, complementary to the sharper mean-dependent cap. -/
theorem target_bridge_moment_variance_uniform (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    4*(targetBridgeMoment p n (n+t) r b * targetBridgeMoment p n (n+t) (r+2) b -
      targetBridgeMoment p n (n+t) (r+1) b ^ 2) ≤
      (((p:ℝ)^2-1)*targetBridgeMoment p n (n+t) r b)^2 := by
  have h := target_bridge_moment_variance_upper p n r t b hn
  have hs := sq_nonneg (((p:ℝ)^2+1)*targetBridgeMoment p n (n+t) r b-
      2*targetBridgeMoment p n (n+t) (r+1) b)
  nlinarith only [h,hs]

/-- Named full-gate certificate for arbitrary-valence and arbitrary-order moment transport. -/
theorem target_batch102_transport_certificate (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    let H := fun j => targetBridgeMoment p n (n+t) j b
    let J := targetAdjustedGrowth p n t
    let delta := ((n+t : ℕ):ℝ)^2-(n:ℝ)^2
    let V := H r*H (r+2)-H (r+1)^2
    let G := targetWeightMoment p n (r+1) b*targetWeightMoment p (n+t) r b-
      targetWeightMoment p n r b*targetWeightMoment p (n+t) (r+1) b
    0 ≤ G ∧ G = J*delta*V ∧
      G ≤ J*delta*((H (r+1)-H r)*((p:ℝ)^2*H r-H (r+1))) ∧
      4*G ≤ J*delta*(((p:ℝ)^2-1)*H r)^2 := by
  have he := target_moment_transport_variance p n r t b hn
  have hu := target_moment_transport_gap_upper p n r t b hn
  have ho := target_weight_moment_target_order p n r t b hn
  have hvar := target_bridge_moment_variance_uniform p n r t b hn
  have hm : (n:ℝ) ≤ ((n+t : ℕ):ℝ) := by exact_mod_cast (show n ≤ n+t by omega)
  have hd : 0 ≤ ((n+t : ℕ):ℝ)^2-(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ ((n+t : ℕ):ℝ)+(n:ℝ) by positivity)]
  have hh := mul_le_mul_of_nonneg_left hvar (mul_nonneg (target_adjusted_growth_nonneg p n t hn) hd)
  refine ⟨sub_nonneg.mpr ho,he,hu,?_⟩
  dsimp only
  rw [he]
  nlinarith only [hh]

end Goodman
end
end
