module

public import Goodman.Global.SexticPhaseCone

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Triangle constraint in normalized phase coordinates. -/
theorem normalized_phase_triangle (z : ℂ) : ‖z‖ ≤ 1+‖(1 : ℂ)-z‖ := by
  have he : (1 : ℂ)-(1-z) = z := by ring
  simpa only [he,norm_one] using (norm_sub_le (1 : ℂ) ((1 : ℂ)-z))

/-- The phase disk and exterior first coefficient yield a sharper fourth-row radius. -/
theorem sextic_fourth_phase_radius (z : ℂ) (r : ℝ) (hm : 7/2*r < ‖z‖)
    (hdist : ‖(1 : ℂ)-z‖ < 1-11/4*r) : r < 8/25 := by
  have ht := normalized_phase_triangle z
  linarith only [hm,hdist,ht]

/-- The normalized fourth-row restriction implies a smaller annulus. -/
theorem sextic_fourth_counterexample_radius_sharp (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hq : Q.coeff 0 ≠ 0)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    1/7 < ‖u‖ ∧ ‖u‖ < 8/25 := by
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
  exact ⟨hr,sextic_fourth_phase_radius z ‖u‖ hm' hdist⟩

/-- Both unresolved rows satisfy a radius bound from the strict normalized quotient gap. -/
theorem sextic_all_phase_radius (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hm : 6*r^2 < ‖z‖^2) (hdist : ‖(1 : ℂ)-z‖ < 1-3/2*r) : r < 36/71 := by
  have hm' : 22/9*r < ‖z‖ := by
    by_contra h
    have hle : ‖z‖ ≤ 22/9*r := le_of_not_gt h
    have hp := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 22/9*r+‖z‖ by positivity)
    nlinarith only [hp,hm,sq_nonneg r]
  have ht := normalized_phase_triangle z
  linarith only [hm',hdist,ht]

/-- The general bivalent sextic counterexample region has a smaller second-zero radius. -/
theorem bivalent_sextic_counterexample_radius_sharp (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval) (n : ℕ) (hn : 2 < n)
    (hbad : bound 2 n P.coeff < ‖P.coeff n‖) :
    (n = 3 ∨ n = 4) ∧ ∃ (u : ℂ) (Q : Polynomial ℂ), u ≠ 0 ∧ P = X*(X-C u)*Q ∧
      Q.natDegree = 4 ∧ (∀ a ∈ Q.roots, 1 ≤ ‖a‖) ∧ Q.coeff 0 ≠ 0 ∧
      ‖u‖ < 36/71 ∧ (n = 4 → 1/7 < ‖u‖ ∧ ‖u‖ < 8/25) := by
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
    convert hrel using 1; ring
  have hsum := (mul_lt_mul_iff_of_pos_right (mul_pos hr hqpos)).mp hprod
  have hdist : ‖(1 : ℂ)-z‖ < 1-3/2*r := by linarith only [hsum]
  refine ⟨hrow,u,Q,hu,hf,hQ,hE,hq,sextic_all_phase_radius z r hr hm hdist,?_⟩
  intro hrow4
  subst n
  exact sextic_fourth_counterexample_radius_sharp P Q u hf hQ hE hq hbad

end Goodman
end
end
