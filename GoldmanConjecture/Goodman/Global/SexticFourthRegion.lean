module

public import Goodman.Global.SexticSmallZero

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The fourth row has a substantially larger relative-zero region than the
    third row. The factor 4/11 is sufficient even if a₂ vanishes. -/
theorem sextic_zero_pair_fourth_outer_relative (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hr : 4*‖Q.coeff 0‖ ≤ 11*‖P.coeff 1‖+4*‖P.coeff 2‖) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have hh := zero_pair_fourth_newton_bound P Q u hf hE
  rw [hd] at hh
  norm_num at hh
  have hrow : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [hrow]
  linarith only [hh,hr]

/-- An independent quotient-ratio exclusion specific to row four. -/
theorem sextic_zero_pair_fourth_ratio (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hs : ‖Q.coeff 1‖ ≤ (7/2 : ℝ)*‖Q.coeff 0‖) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have hh := (zero_pair_newton_ratio_bounds P Q u (7/2) hf hE (by norm_num) hs).2
  rw [hd] at hh
  norm_num at hh
  have hrow : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [hrow]
  linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

/-- A strict fourth-row violation requires both a smaller annulus and a
    substantially larger quotient ratio. -/
theorem sextic_fourth_counterexample_refined (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    (1/7 : ℝ) < ‖u‖ ∧ ‖u‖ < 4/11 ∧
    (7/2 : ℝ)*‖Q.coeff 0‖ < ‖Q.coeff 1‖ ∧
    11*‖P.coeff 1‖+4*‖P.coeff 2‖ < 4*‖Q.coeff 0‖ := by
  have hr : 11*‖P.coeff 1‖+4*‖P.coeff 2‖ < 4*‖Q.coeff 0‖ := by
    by_contra h
    exact (not_lt_of_ge (sextic_zero_pair_fourth_outer_relative P Q u hf hd hE (le_of_not_gt h))) hbad
  have hlo : (1/7 : ℝ) < ‖u‖ := by
    by_contra h
    exact (not_lt_of_ge (sextic_zero_pair_small_radius_fourth P Q u hf hd hE (le_of_not_gt h))) hbad
  have hhi : ‖u‖ < (4/11 : ℝ) := by
    by_contra h
    have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
    rw [norm_neg,norm_mul] at hA
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg (Q.coeff 0))
    linarith only [hr,hA,hh,norm_nonneg (P.coeff 2)]
  have hs : (7/2 : ℝ)*‖Q.coeff 0‖ < ‖Q.coeff 1‖ := by
    by_contra h
    exact (not_lt_of_ge (sextic_zero_pair_fourth_ratio P Q u hf hd hE (le_of_not_gt h))) hbad
  exact ⟨hlo,hhi,hs,hr⟩

end Goodman
end
end
