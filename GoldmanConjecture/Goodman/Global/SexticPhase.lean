module

public import Goodman.Global.SexticFourthRegion

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Exact Euclidean identity, with no reality restriction on z. -/
theorem complex_one_sub_norm_square (z : ℂ) :
    ‖(1 : ℂ)-z‖^2 = 1-2*z.re+‖z‖^2 := by
  rw [Complex.sq_norm ((1 : ℂ)-z),Complex.sq_norm z,Complex.normSq_apply ((1 : ℂ)-z),Complex.normSq_apply z]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

/-- A small normalized second coefficient forces a quantitative phase alignment. -/
theorem sextic_phase_disk_projection (z : ℂ) (r : ℝ) (hr : 1/7 < r)
    (hm : 7/2*r < ‖z‖) (hdist : ‖(1 : ℂ)-z‖ < 1-11/4*r) :
    11/4*r+75/32*r^2 < z.re ∧ 691/224*r < z.re ∧ |z.im| < 1-11/4*r := by
  have hr0 : 0 < r := by linarith only [hr]
  have hnon := norm_nonneg ((1 : ℂ)-z)
  have hs : ‖(1 : ℂ)-z‖^2 < (1-11/4*r)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hdist) (show 0 < 1-11/4*r+‖(1 : ℂ)-z‖ by linarith only [hdist,hnon])]
  have hm2 : (7/2*r)^2 < ‖z‖^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hm) (show 0 < ‖z‖+7/2*r by linarith only [hm,hr0])]
  have he := complex_one_sub_norm_square z
  have hre : 11/4*r+75/32*r^2 < z.re := by nlinarith only [hs,hm2,he]
  have hp := mul_pos (show 0 < r-1/7 by linarith only [hr]) hr0
  have him : |z.im| ≤ ‖(1 : ℂ)-z‖ := by
    have hh := Complex.abs_im_le_norm ((1 : ℂ)-z)
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] using hh
  exact ⟨hre,by nlinarith only [hre,hp],him.trans_lt hdist⟩

/-- First two coefficients of the zero-pair factorization, in normalized form. -/
theorem zero_pair_normalized_low_norms (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hq : Q.coeff 0 ≠ 0) :
    ‖P.coeff 1‖ = ‖u‖*‖Q.coeff 0‖ ∧
    ‖P.coeff 2‖ = ‖Q.coeff 0‖*‖(1 : ℂ)-u*(Q.coeff 1/Q.coeff 0)‖ := by
  have h1 : P.coeff 1 = -(u*Q.coeff 0) := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (0+1) = _
    rw [coeff_X_mul,sub_mul,coeff_sub,coeff_C_mul]
    simp
  have h2 : P.coeff 2 = Q.coeff 0-u*Q.coeff 1 := by
    rw [hf,mul_assoc]
    change (X*((X-C u)*Q)).coeff (1+1) = _
    rw [coeff_X_mul,sub_mul,coeff_sub]
    have hx : (X*Q).coeff 1 = Q.coeff 0 := coeff_X_mul Q 0
    have hc : (C u*Q).coeff 1 = u*Q.coeff 1 := by rw [coeff_C_mul]
    rw [hx,hc]
  have he : Q.coeff 0-u*Q.coeff 1 = Q.coeff 0*((1 : ℂ)-u*(Q.coeff 1/Q.coeff 0)) := by
    field_simp [hq] <;> ring
  constructor
  · rw [h1,norm_neg,norm_mul]
  · rw [h2,he,norm_mul]

/-- Refine the certified fourth-row counterexample region by complex phase. -/
theorem sextic_fourth_counterexample_phase (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hq : Q.coeff 0 ≠ 0)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    let z := u*(Q.coeff 1/Q.coeff 0)
    11/4*‖u‖+75/32*‖u‖^2 < z.re ∧
    691/224*‖u‖ < z.re ∧ |z.im| < 1-11/4*‖u‖ := by
  obtain ⟨hr,_,hm,hrel⟩ := sextic_fourth_counterexample_refined P Q u hf hd hE hbad
  obtain ⟨h1,h2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  let z := u*(Q.coeff 1/Q.coeff 0)
  have hqpos : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hq
  have hu : 0 < ‖u‖ := by linarith only [hr]
  have hratio : 7/2 < ‖Q.coeff 1‖/‖Q.coeff 0‖ := (lt_div_iff₀ hqpos).mpr hm
  have hm' : 7/2*‖u‖ < ‖z‖ := by
    dsimp only [z]
    rw [norm_mul,norm_div]
    nlinarith only [mul_lt_mul_of_pos_left hratio hu]
  rw [h1,h2] at hrel
  have hprod : (11*‖u‖+4*‖(1 : ℂ)-z‖)*‖Q.coeff 0‖ < 4*‖Q.coeff 0‖ := by
    dsimp only [z]
    nlinarith only [hrel]
  have hsum := (mul_lt_mul_iff_of_pos_right hqpos).mp hprod
  have hdist : ‖(1 : ℂ)-z‖ < 1-11/4*‖u‖ := by linarith only [hsum]
  exact sextic_phase_disk_projection z ‖u‖ hr hm' hdist

end Goodman
end
end
