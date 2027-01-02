module

public import Goodman.Global.SexticCounterexample

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The fourth Goodman row is valid for a sufficiently small second zero,
    even without invoking bivalence beyond exteriority of the quotient. -/
theorem sextic_zero_pair_small_radius_fourth (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hu : ‖u‖ ≤ 1/7) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have hU := zero_pair_constant_ratio P Q u 4 hf (by
    have hh := exterior_polynomial_coeff Q hE 1
    rw [hd] at hh
    norm_num [Nat.choose] at hh
    exact hh)
  have h2 := exterior_polynomial_coeff Q hE 2
  have h3 := exterior_polynomial_coeff Q hE 3
  rw [hd] at h2 h3
  norm_num [Nat.choose] at h2 h3
  have ht := norm_sub_le (Q.coeff 2) (u*Q.coeff 3)
  rw [← (zero_pair_coefficients P Q u hf).2 2,norm_mul] at ht
  have hscale := mul_le_mul_of_nonneg_left h3 (norm_nonneg u)
  have hsmall := mul_le_mul_of_nonneg_right hu (norm_nonneg (Q.coeff 0))
  have hrow : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [hrow]
  nlinarith only [hA,hU,h2,ht,hscale,hsmall]

/-- A fourth-row sextic counterexample with a saturated zero pair must
    lie strictly between two explicit radii. -/
theorem sextic_fourth_counterexample_radius (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hu : u ≠ 0)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    (1/7 : ℝ) < ‖u‖ ∧ ‖u‖ < 2/3 := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hdQ : Q.natDegree = 4 := by
    have hh := zero_pair_quotient_degree P Q u hf hP
    omega
  constructor
  · by_contra h
    exact (not_lt_of_ge (sextic_zero_pair_small_radius_fourth P Q u hf hdQ hE (le_of_not_gt h))) hbad
  · by_contra h
    have hrel : 2*‖P.coeff 1‖ ≤ ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖) := by
      have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (show 0 ≤ 3*‖P.coeff 1‖+2*‖P.coeff 2‖ by positivity)
      linarith only [hh,norm_nonneg (P.coeff 2)]
    have hh := sextic_zero_pair_relative_fourth P Q u hd hf hE hu hrel
    have hrow : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [hrow] at hbad
    exact (not_lt_of_ge hh) hbad

end Goodman
end
end
