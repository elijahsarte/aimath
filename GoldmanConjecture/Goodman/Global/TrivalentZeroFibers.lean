module

public import Goodman.Global.TrivalentSeven
public import Goodman.Global.ExteriorFourthNewton
public import Goodman.Global.ZeroPairRatio

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A simple-zero exterior quotient of degree at most eight satisfies all
    trivalent Goodman rows (no independent valence hypothesis needed). -/
theorem trivalent_simple_zero_degree_nine_goodman (P Q : Polynomial ℂ)
    (hf : P = X*Q) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hd : Q.natDegree ≤ 8)
    (n : ℕ) (hn : 3 < n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  have hc (j : ℕ) : P.coeff (j+1) = Q.coeff j := by rw [hf,coeff_X_mul]
  have hrow : bound 3 n P.coeff = D 3 1 n*‖P.coeff 1‖+D 3 2 n*‖P.coeff 2‖+D 3 3 n*‖P.coeff 3‖ := by
    norm_num [bound,Finset.sum_range_succ]
  have hA := norm_nonneg (Q.coeff 0)
  have hB := norm_nonneg (Q.coeff 1)
  have hC := norm_nonneg (Q.coeff 2)
  by_cases hn4 : n = 4
  · subst n
    rw [hrow,hc 0,hc 1,hc 2,hc 3]
    norm_num [D,Nat.factorial]
    by_cases hsmall : ‖Q.coeff 1‖ ≤ 4*‖Q.coeff 0‖
    · have hh := exterior_third_four_radius_bound Q hE hsmall
      have hD : (Q.natDegree : ℝ) ≤ 8 := by exact_mod_cast hd
      have h1 := mul_le_mul_of_nonneg_right hD hA
      have h2 := mul_le_mul_of_nonneg_right hD hB
      nlinarith only [hh,h1,h2,hA,hB,hC]
    · have hh := exterior_polynomial_coeff Q hE 3
      have hb : (Q.natDegree.choose 3 : ℝ) ≤ 56 := by
        exact_mod_cast (show Q.natDegree.choose 3 ≤ 56 from (Nat.choose_le_choose 3 hd).trans (by decide))
      have hb' := hh.trans (mul_le_mul_of_nonneg_right hb hA)
      linarith only [hb',lt_of_not_ge hsmall,hA,hC]
  have hn5 : 5 ≤ n := by omega
  have he : P.coeff n = Q.coeff (n-1) := by
    simpa only [show n-1+1 = n by omega] using hc (n-1)
  have hh := exterior_polynomial_coeff Q hE (n-1)
  have hb : (Q.natDegree.choose (n-1) : ℝ) ≤ 70 := by
    exact_mod_cast (show Q.natDegree.choose (n-1) ≤ 70 from
      (Nat.choose_le_choose (n-1) hd).trans ((Nat.choose_le_middle (n-1) 8).trans (by decide)))
  have hb' := hh.trans (mul_le_mul_of_nonneg_right hb hA)
  have hw := d_target_mono 3 1 5 n (by decide) (by decide) (by decide) hn5
  have hw' : (70 : ℝ) ≤ D 3 1 n := by
    have heq : D 3 1 5 = 70 := by norm_num [D,Nat.factorial]
    rwa [heq] at hw
  have hw1 := mul_le_mul_of_nonneg_right hw' hA
  have hw2 := mul_nonneg (d_nonneg 3 2 n (by decide) hn) hB
  have hw3 := mul_nonneg (d_nonneg 3 3 n (by decide) hn) hC
  rw [hrow,he,hc 0,hc 1,hc 2]
  linarith only [hb',hw1,hw2,hw3]

/-- A second zero-fiber class for the trivalent degree-seven problem.
    The exterior quotient is a quintic and the first quotient coefficient
    can be as large as 13/4 times the constant term. -/
theorem trivalent_seven_zero_pair_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 7) (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hf : P = X*(X-C u)*Q) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hs : ‖Q.coeff 1‖ ≤ (13/4 : ℝ)*‖Q.coeff 0‖)
    (n : ℕ) (hn : 3 < n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases hn4 : n = 4
  · subst n
    have hP : P ≠ 0 := by intro h; simp [h] at hd
    have hdQ : Q.natDegree = 5 := by
      have hh := zero_pair_quotient_degree P Q u hf hP
      omega
    have hh := (zero_pair_newton_ratio_bounds P Q u (13/4) hf hE (by norm_num) hs).2
    rw [hdQ] at hh
    norm_num at hh
    have hrow : bound 3 4 P.coeff = 14*‖P.coeff 1‖+14*‖P.coeff 2‖+6*‖P.coeff 3‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [hrow]
    linarith only [hh,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3)]
  exact trivalent_seven_goodman_from_five P hd h0 hv n (by omega)

/-- A larger second zero also suffices to prove all rows of the trivalent
    degree-seven polynomial, without a quotient-ratio restriction. -/
theorem trivalent_seven_outer_pair_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 7) (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hf : P = X*(X-C u)*Q) (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hu : (25/37 : ℝ) ≤ ‖u‖) (n : ℕ) (hn : 3 < n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases hn4 : n = 4
  · subst n
    have hP : P ≠ 0 := by intro h; simp [h] at hd
    have hdQ : Q.natDegree = 5 := by
      have hh := zero_pair_quotient_degree P Q u hf hP
      omega
    have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
    rw [norm_neg,norm_mul] at hA
    have hU := mul_le_mul_of_nonneg_right hu (norm_nonneg (Q.coeff 0))
    rw [← hA] at hU
    have hh := zero_pair_fourth_newton_bound P Q u hf hE
    rw [hdQ] at hh
    norm_num at hh
    have hrow : bound 3 4 P.coeff = 14*‖P.coeff 1‖+14*‖P.coeff 2‖+6*‖P.coeff 3‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [hrow]
    linarith only [hh,hU,norm_nonneg (P.coeff 2),norm_nonneg (P.coeff 3)]
  exact trivalent_seven_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
