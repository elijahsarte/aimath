module

public import Goodman.Global.SexticAllPhase

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A fourth-row phase disk and the exterior-root first-coefficient bound force a cone. -/
theorem sextic_fourth_phase_cone (z : ℂ) (r : ℝ) (hr : 1/7 < r)
    (hmax : ‖z‖ ≤ 4*r) (hdist : ‖(1 : ℂ)-z‖ < 1-11/4*r) :
    5/6*‖z‖ < z.re := by
  have hr0 : 0 < r := by linarith only [hr]
  have hn := norm_nonneg ((1 : ℂ)-z)
  have hrmax : r < 4/11 := by linarith only [hn,hdist]
  have hs : ‖(1 : ℂ)-z‖^2 < (1-11/4*r)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hdist) (show 0 < 1-11/4*r+‖(1 : ℂ)-z‖ by linarith only [hdist,hn])]
  have he := complex_one_sub_norm_square z
  have hgap : 0 ≤ ‖z‖^2-5/3*‖z‖+11/2*r-121/16*r^2 := by
    by_cases hsmall : r ≤ 1/6
    · have hp := mul_nonneg (sub_nonneg.mpr hmax)
        (show 0 ≤ 5/3- (‖z‖+4*r) by linarith only [hsmall,hmax])
      have hq := mul_pos hr0 (show 0 < 135/16*r-7/6 by linarith only [hr])
      nlinarith only [hp,hq]
    · have hp := mul_nonneg (show 0 ≤ r-1/6 by linarith only [hsmall])
        (show 0 ≤ 11/2-121/16*(r+1/6) by linarith only [hrmax])
      nlinarith only [hp,sq_nonneg (‖z‖-5/6)]
  nlinarith only [he,hs,hgap]

/-- The cone applies to the complex zero-pair factorization, using its first-weight bound. -/
theorem sextic_fourth_counterexample_cone (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hq : Q.coeff 0 ≠ 0)
    (hmax : ‖Q.coeff 1‖ ≤ 4*‖Q.coeff 0‖)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    let z := u*(Q.coeff 1/Q.coeff 0)
    5/6*‖z‖ < z.re := by
  obtain ⟨hr,_,_,hrel⟩ := sextic_fourth_counterexample_refined P Q u hf hd hE hbad
  obtain ⟨h1,h2⟩ := zero_pair_normalized_low_norms P Q u hf hq
  let z := u*(Q.coeff 1/Q.coeff 0)
  have hqpos : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hq
  have hratio : ‖Q.coeff 1‖/‖Q.coeff 0‖ ≤ 4 := (div_le_iff₀ hqpos).mpr hmax
  have hupper : ‖z‖ ≤ 4*‖u‖ := by
    dsimp only [z]
    rw [norm_mul,norm_div]
    calc
      ‖u‖*(‖Q.coeff 1‖/‖Q.coeff 0‖) ≤ ‖u‖*4 := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      _ = _ := by ring
  rw [h1,h2] at hrel
  have hprod : (11*‖u‖+4*‖(1 : ℂ)-z‖)*‖Q.coeff 0‖ < 4*‖Q.coeff 0‖ := by
    dsimp only [z]
    nlinarith only [hrel]
  have hsum := (mul_lt_mul_iff_of_pos_right hqpos).mp hprod
  have hdist : ‖(1 : ℂ)-z‖ < 1-11/4*‖u‖ := by linarith only [hsum]
  exact sextic_fourth_phase_cone z ‖u‖ hr hupper hdist

/-- Every fourth-row bivalent sextic violation admits a zero-pair factorization in the cone. -/
theorem bivalent_sextic_fourth_counterexample_cone (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ (u : ℂ) (Q : Polynomial ℂ), u ≠ 0 ∧ P = X*(X-C u)*Q ∧ Q.natDegree = 4 ∧
      (∀ a ∈ Q.roots, 1 ≤ ‖a‖) ∧ Q.coeff 0 ≠ 0 ∧
      5/6*‖u*(Q.coeff 1/Q.coeff 0)‖ < (u*(Q.coeff 1/Q.coeff 0)).re := by
  obtain ⟨_,_,_,_,_,u,Q,c,hu,_,hf,hQ,hE,hq,_,hc4,he,_,_⟩ :=
    bivalent_sextic_counterexample_region P hd h0 hv 4 (by omega) hbad
  have hmax : ‖Q.coeff 1‖ ≤ 4*‖Q.coeff 0‖ := by
    rw [he]
    exact mul_le_mul_of_nonneg_right hc4 (norm_nonneg _)
  exact ⟨u,Q,hu,hf,hQ,hE,hq,sextic_fourth_counterexample_cone P Q u hf hQ hE hq hmax hbad⟩

end Goodman
end
end
