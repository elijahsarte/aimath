module

public import Goodman.Global.SexticThirdRadiusSharp
public import Goodman.Global.SexticAbsoluteBoundary
public import Goodman.Global.TargetMomentAdaptiveTail
public import Goodman.Global.TargetRelativeGap
public import Goodman.Global.TargetNormalizedOrder
public import Goodman.Global.TargetMajorantGap

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- Squared phase eliminates the residual and improves the radius ceiling at high first moment. -/
theorem third_squared_phase_radius_scalar (s r t : ℝ)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hsq : 8 < s^2)
    (hr : 0 ≤ r) (hr2 : 8*r^2 < 1) (ht : 0 ≤ t)
    (htri : r*s-1 ≤ t)
    (hbad : ((32+s^2)*r+32*t)^2 < s^2*(40+24*t^2-15*r^2*s^2)) :
    r*(32+32*s+4*s^2) < 32+8*s := by
  have hs16 : s^2 ≤ 16 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs4) (show 0 ≤ 4+s by linarith only [hs])]
  by_cases hq : r*s ≤ 1
  · have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ 32+32*s+4*s^2 by positivity)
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
      (add_nonneg (by positivity : 0 ≤ 64*(32+s^2)*r) (mul_nonneg hc (add_nonneg ht hq')))
    have hh : ((32+s^2)*r+32*(r*s-1))^2 < (s*(8-3*r*s))^2 := by
      nlinarith only [hbad,hdiff]
    have hR : 0 ≤ s*(8-3*r*s) := mul_nonneg hs (by linarith only [hqs])
    by_contra hn
    have hge : s*(8-3*r*s) ≤ (32+s^2)*r+32*(r*s-1) := by
      nlinarith only [le_of_not_gt hn]
    have hsum : 0 ≤ (32+s^2)*r+32*(r*s-1)+s*(8-3*r*s) :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) hq')) hR
    have hprod := mul_nonneg (sub_nonneg.mpr hge) hsum
    nlinarith only [hh,hprod]

/-- One named promotion theorem collects the third-row moment, phase and radius constraints. -/
theorem sextic_third_batch92_region (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = a+b+c+d)
    (h2 : Q.coeff 2 = a*b+a*c+a*d+b*c+b*d+c*d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 3 P.coeff < ‖P.coeff 3‖) :
    let S := ‖a+b+c+d‖
    let r := ‖u‖
    let T := ‖1-u*(a+b+c+d)‖
    8 < S^2 ∧ 8*r^2 < 1 ∧ T < 1-12*r/5 ∧
      2*(4-S)*T < r*(S^2-8) ∧
      ((32+S^2)*r+32*T)^2 < S^2*(40+24*T^2-15*r^2*S^2) ∧
      r*(32+32*S+4*S^2) < 32+8*S := by
  have hm := sextic_third_counterexample_adaptive_moment P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hr := sextic_third_counterexample_sharp_radius P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hp := sextic_third_counterexample_phase_refined P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have ht := sextic_third_counterexample_tradeoff P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hsq := sextic_third_counterexample_squared_phase P Q u a b c d hf h0 h1 h2 ha hb hc hd hbad
  have hs4 : ‖a+b+c+d‖ ≤ 4 := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,ha,hb,hc,hd]
  have he : (1:ℂ)-(1-u*(a+b+c+d)) = u*(a+b+c+d) := by ring
  have htri := norm_sub_le (1:ℂ) (1-u*(a+b+c+d))
  rw [he,norm_one,norm_mul] at htri
  exact ⟨hm,hr.2,hp.2,ht.1,hsq,third_squared_phase_radius_scalar _ _ _ (norm_nonneg _) hs4 hm
    (norm_nonneg _) hr.2 (norm_nonneg _) (by linarith only [htri]) hsq⟩

/-- Original, unadjusted weight moments are also log-convex at arbitrary order. -/
theorem target_weight_moment_log_convex (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n (r+1) b ^ 2 ≤ targetWeightMoment p n r b * targetWeightMoment p n (r+2) b := by
  let w : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖)
  let x : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^2
  have hw (j : ℕ) (hj : j ∈ Finset.range p) : 0 ≤ w j := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    dsimp only [w]
    exact mul_nonneg (by positivity) (mul_nonneg (d_nonneg p (j+1) n hjp hn) (norm_nonneg _))
  have h0 : (∑ j ∈ Finset.range p, w j) = targetWeightMoment p n r b := rfl
  have h1 : (∑ j ∈ Finset.range p, w j*x j) = targetWeightMoment p n (r+1) b := by
    unfold targetWeightMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+1) = 2*r+2 by omega,pow_add]
    ring
  have h2 : (∑ j ∈ Finset.range p, w j*x j^2) = targetWeightMoment p n (r+2) b := by
    unfold targetWeightMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+2) = 2*r+4 by omega,pow_add]
    ring
  have h := finite_weighted_variance_nonneg p w x hw
  rw [h0,h1,h2] at h
  exact h

/-- A variance-sensitive remainder lower bound using two adjusted moments. -/
theorem target_moment_variance_tail (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedMoment p n r b ^ 2 ≤ targetWeightMoment p n r b *
      ((n : ℝ)^2*targetAdjustedMoment p n r b-targetAdjustedMoment p n (r+1) b) := by
  rw [← target_weight_moment_step p n (r+1) b, ← target_weight_moment_step p n r b]
  have h := target_weight_moment_log_convex p n r b hn
  change targetWeightMoment p n (r+1) b ^ 2 ≤ targetWeightMoment p n r b * targetWeightMoment p n (r+1+1) b at h
  nlinarith only [h]

/-- One named promotion theorem joins the exact finite expansion and both remainder controls. -/
theorem target_batch92_expansion_certificate (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    let E := (n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r
    E = targetWeightMoment p n r b ∧
    bound p n b ≤ E ∧ E ≤ (p : ℝ)^(2*r)*bound p n b ∧
    ((n : ℝ)^2-(p : ℝ)^2)*E ≤ targetAdjustedMoment p n r b ∧
    targetAdjustedMoment p n r b ≤ ((n : ℝ)^2-1)*E ∧
    targetAdjustedMoment p n r b ^ 2 ≤ E*((n : ℝ)^2*targetAdjustedMoment p n r b-targetAdjustedMoment p n (r+1) b) := by
  have he := target_majorant_moment_expansion p n r b
  have h : (n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r = targetWeightMoment p n r b := by linarith only [he]
  have hb := target_majorant_moment_remainder p n r b hn
  have ha := target_moment_adaptive_expansion_tail p n r b hn
  have hv := target_moment_variance_tail p n r b hn
  rw [← h] at hv
  exact ⟨h,hb.1,hb.2,ha.1,ha.2,hv⟩

end Goodman
end
end
