module

public import Goodman.Global.SexticPhase
public import Goodman.Global.SexticCounterexample

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Necessary phase condition from the small normalized second coefficient. -/
theorem sextic_all_phase_disk (z : ℂ) (r : ℝ)
    (hm : 6*r^2 < ‖z‖^2) (hd : ‖(1 : ℂ)-z‖ < 1-3/2*r) :
    r < 2/3 ∧ 3/2*r+15/8*r^2 < z.re ∧ |z.im| < 1-3/2*r := by
  have hn := norm_nonneg ((1 : ℂ)-z)
  have hs : ‖(1 : ℂ)-z‖^2 < (1-3/2*r)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hd) (show 0 < 1-3/2*r+‖(1 : ℂ)-z‖ by linarith only [hd,hn])]
  have he := complex_one_sub_norm_square z
  have him : |z.im| ≤ ‖(1 : ℂ)-z‖ := by
    have hh := Complex.abs_im_le_norm ((1 : ℂ)-z)
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] using hh
  exact ⟨by linarith only [hn,hd],by nlinarith only [hs,hm,he],him.trans_lt hd⟩

/-- Both unresolved sextic rows obey a complex phase restriction; no reality hypothesis. -/
theorem bivalent_sextic_counterexample_all_phase (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (n : ℕ) (hn : 2 < n)
    (hbad : bound 2 n P.coeff < ‖P.coeff n‖) :
    (n = 3 ∨ n = 4) ∧ ∃ (u : ℂ) (Q : Polynomial ℂ), u ≠ 0 ∧ P = X*(X-C u)*Q ∧
      Q.natDegree = 4 ∧ (∀ a ∈ Q.roots, 1 ≤ ‖a‖) ∧ Q.coeff 0 ≠ 0 ∧
      ‖u‖ < 2/3 ∧ 3/2*‖u‖+15/8*‖u‖^2 < (u*(Q.coeff 1/Q.coeff 0)).re ∧
      |(u*(Q.coeff 1/Q.coeff 0)).im| < 1-3/2*‖u‖ := by
  obtain ⟨hrow,_,_,_,_,u,Q,c,hu,_,hf,hQ,hE,hq,_,hc4,he,hrel,hrel2⟩ :=
    bivalent_sextic_counterexample_region P hd h0 hv n hn hbad
  obtain ⟨h1,h2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  let r := ‖u‖
  let z := u*(Q.coeff 1/Q.coeff 0)
  have hr : 0 < r := norm_pos_iff.mpr hu
  have hqpos : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hq
  have hc2 : 6 < c^2 := by
    by_contra h
    have hleft : 0 ≤ (8-2*c)*‖P.coeff 2‖ := mul_nonneg (by linarith only [hc4]) (norm_nonneg _)
    have hright : (c^2-6)*‖P.coeff 1‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (norm_nonneg _)
    linarith only [hleft,hright,hrel2]
  have hz : ‖z‖ = r*c := by
    dsimp only [z,r]
    rw [norm_mul,norm_div,he]
    have hcancel : (c*‖Q.coeff 0‖)/‖Q.coeff 0‖ = c := by
      field_simp [ne_of_gt hqpos]
    rw [hcancel]
  have hm : 6*r^2 < ‖z‖^2 := by
    rw [hz]
    nlinarith only [mul_pos (sub_pos.mpr hc2) (mul_pos hr hr)]
  rw [h1,h2] at hrel
  change r*(3*(r*‖Q.coeff 0‖)+2*(‖Q.coeff 0‖*‖(1 : ℂ)-z‖)) < 2*(r*‖Q.coeff 0‖) at hrel
  have hprod : (3*r+2*‖(1 : ℂ)-z‖)*(r*‖Q.coeff 0‖) < 2*(r*‖Q.coeff 0‖) := by
    convert hrel using 1 <;> ring
  have hsum := (mul_lt_mul_iff_of_pos_right (mul_pos hr hqpos)).mp hprod
  have hdist : ‖(1 : ℂ)-z‖ < 1-3/2*r := by linarith only [hsum]
  obtain ⟨hr2,hre,him⟩ := sextic_all_phase_disk z r hm hdist
  exact ⟨hrow,u,Q,hu,hf,hQ,hE,hq,hr2,hre,him⟩

end Goodman
end
end
