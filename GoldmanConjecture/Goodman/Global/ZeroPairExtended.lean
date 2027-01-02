module

public import Goodman.Global.ZeroPairRatio
public import Goodman.Global.SimpleZeroSevenPolar

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The ratio threshold adapts to the first two coefficients rather than
    discarding their relative magnitudes. -/
theorem bivalent_sextic_adaptive_quotient_goodman (P Q : Polynomial ℂ) (u : ℂ) (c : ℝ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hv : AtMostValent 2 P.eval) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hc : 0 ≤ c) (hsmall : ‖Q.coeff 1‖ ≤ c*‖Q.coeff 0‖)
    (hrel : (c^2-6)*‖P.coeff 1‖ ≤ (8-2*c)*‖P.coeff 2‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hdQ : Q.natDegree = 4 := by
    have h := zero_pair_quotient_degree P Q u hf hP
    omega
  have h0 : P.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,hf]; simp
  have hh := zero_pair_newton_ratio_bounds P Q u c hf hE hc hsmall
  rw [hdQ] at hh
  norm_num at hh
  by_cases h3 : n = 3
  · subst n
    have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he]
    nlinarith only [hh.1,hrel]
  by_cases h4 : n = 4
  · subst n
    by_cases hb : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖
    · exact bivalent_sextic_fourth_pair_region P hd h0 hv hb
    have hc3 : c ≤ 3 := by
      by_contra h
      have hge : 9 ≤ c^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ c-3 by linarith only [lt_of_not_ge h]) (show 0 ≤ c+3 by positivity)]
      have ha := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ c^2-6 by linarith only [hge]) (norm_nonneg (P.coeff 1))
      have hb' := mul_le_mul_of_nonneg_right (show 8-2*c ≤ 2 by linarith only [lt_of_not_ge h]) (norm_nonneg (P.coeff 2))
      linarith only [ha,hb',hrel,lt_of_not_ge hb,norm_nonneg (P.coeff 2)]
    have hs3 := hsmall.trans (mul_le_mul_of_nonneg_right hc3 (norm_nonneg (Q.coeff 0)))
    have hh3 := zero_pair_newton_ratio_bounds P Q u 3 hf hE (by norm_num) hs3
    rw [hdQ] at hh3
    norm_num at hh3
    have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he]
    linarith only [hh3.2,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

/-- In particular c=3 is allowed when the quadratic coefficient is
    at least three halves of the linear coefficient. -/
theorem bivalent_sextic_ratio_three_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hv : AtMostValent 2 P.eval) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hsmall : ‖Q.coeff 1‖ ≤ 3*‖Q.coeff 0‖)
    (hb : 3*‖P.coeff 1‖ ≤ 2*‖P.coeff 2‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  apply bivalent_sextic_adaptive_quotient_goodman P Q u 3 hd hf hv hE (by norm_num) hsmall _ n hn
  simpa only [show (3 : ℝ)^2-6 = 3 by norm_num,show (8 : ℝ)-2*3 = 2 by norm_num] using hb

/-- Control the constant coefficient of the exterior quotient by the two
    initial coefficients of a zero-pair factorization. -/
theorem zero_pair_constant_ratio (P Q : Polynomial ℂ) (u : ℂ) (c : ℝ)
    (hf : P = X*(X-C u)*Q) (hsmall : ‖Q.coeff 1‖ ≤ c*‖Q.coeff 0‖) :
    ‖Q.coeff 0‖ ≤ ‖P.coeff 2‖+c*‖P.coeff 1‖ := by
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have he : Q.coeff 0 = P.coeff 2+u*Q.coeff 1 := by
    rw [show P.coeff 2 = Q.coeff 0-u*Q.coeff 1 from (zero_pair_coefficients P Q u hf).2 0]
    ring
  have ht := norm_add_le (P.coeff 2) (u*Q.coeff 1)
  rw [← he,norm_mul] at ht
  have hh := mul_le_mul_of_nonneg_left hsmall (norm_nonneg u)
  have hA' := congrArg (fun x : ℝ => c*x) hA
  nlinarith only [ht,hh,hA']

/-- Degree at most eight, with a zero-pair factor and a small first
    coefficient of the exterior quotient. No separate valence hypothesis
    is needed for these coefficient inequalities. -/
theorem zero_pair_degree_eight_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree ≤ 6)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hsmall : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hdR : (Q.natDegree : ℝ) ≤ 6 := by exact_mod_cast hd
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have hU := zero_pair_constant_ratio P Q u 2 hf hsmall
  have hh := zero_pair_newton_ratio_bounds P Q u 2 hf hE (by norm_num) hsmall
  norm_num at hh
  have hDA := mul_le_mul_of_nonneg_right hdR (norm_nonneg (P.coeff 1))
  have hDB := mul_le_mul_of_nonneg_right hdR (norm_nonneg (P.coeff 2))
  have hrow : bound 2 n P.coeff = D 2 1 n*‖P.coeff 1‖+D 2 2 n*‖P.coeff 2‖ := by
    norm_num [bound,Finset.sum_range_succ]
  by_cases h3 : n = 3
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    nlinarith only [hh.1,hDA,norm_nonneg (P.coeff 2)]
  by_cases h4 : n = 4
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    nlinarith only [hh.2,hDA,hDB,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  by_cases h5 : n = 5
  · subst n
    have hthird := exterior_third_two_coefficient_bound Q hE hsmall
    have hDU := mul_le_mul_of_nonneg_right hdR (norm_nonneg (Q.coeff 0))
    have hDL := mul_le_mul_of_nonneg_right hdR (norm_nonneg (Q.coeff 1))
    have hthird' : 6*‖Q.coeff 3‖ ≤ 56*‖Q.coeff 0‖ := by
      nlinarith only [hthird,hDU,hDL,hsmall]
    have hfourth := exterior_polynomial_coeff Q hE 4
    have hb : (Q.natDegree.choose 4 : ℝ) ≤ 15 := by
      exact_mod_cast (show Q.natDegree.choose 4 ≤ 15 from (Nat.choose_le_choose 4 hd).trans (by decide))
    have hfourth' := hfourth.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0)))
    have ht := norm_sub_le (Q.coeff 3) (u*Q.coeff 4)
    rw [← (zero_pair_coefficients P Q u hf).2 3,norm_mul] at ht
    have hscale := mul_le_mul_of_nonneg_left hfourth' (norm_nonneg u)
    have hA' := congrArg (fun x : ℝ => 15*x) hA
    rw [hrow]
    norm_num [D,Nat.factorial]
    nlinarith only [ht,hscale,hA',hthird',hU,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  have hn6 : 6 ≤ n := by omega
  have hb (j : ℕ) : ‖Q.coeff j‖ ≤ 20*‖Q.coeff 0‖ := by
    have hw : (Q.natDegree.choose j : ℝ) ≤ 20 := by
      exact_mod_cast (show Q.natDegree.choose j ≤ 20 from
        (Nat.choose_le_choose j hd).trans ((Nat.choose_le_middle j 6).trans (by decide)))
    exact (exterior_polynomial_coeff Q hE j).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg (Q.coeff 0)))
  have he : P.coeff n = Q.coeff (n-2)-u*Q.coeff (n-2+1) := by
    have h := (zero_pair_coefficients P Q u hf).2 (n-2)
    rw [show n-2+2 = n by omega] at h
    exact h
  have ht := norm_sub_le (Q.coeff (n-2)) (u*Q.coeff (n-2+1))
  rw [← he,norm_mul] at ht
  have hscale := mul_le_mul_of_nonneg_left (hb (n-2+1)) (norm_nonneg u)
  have hA' := congrArg (fun x : ℝ => 20*x) hA
  have hbound : ‖P.coeff n‖ ≤ 60*‖P.coeff 1‖+20*‖P.coeff 2‖ := by
    nlinarith only [ht,hscale,hA',hb (n-2),hU]
  have hw1 := d_target_mono 2 1 6 n (by decide) (by decide) (by decide) hn6
  have hw2 := d_target_mono 2 2 6 n (by decide) (by decide) (by decide) hn6
  have hw1' : (64 : ℝ) ≤ D 2 1 n := by
    have h : D 2 1 6 = 64 := by norm_num [D,Nat.factorial]
    rw [h] at hw1
    exact hw1
  have hw2' : (35 : ℝ) ≤ D 2 2 n := by
    have h : D 2 2 6 = 35 := by norm_num [D,Nat.factorial]
    rw [h] at hw2
    exact hw2
  have hmul1 := mul_le_mul_of_nonneg_right hw1' (norm_nonneg (P.coeff 1))
  have hmul2 := mul_le_mul_of_nonneg_right hw2' (norm_nonneg (P.coeff 2))
  rw [hrow]
  linarith only [hbound,hmul1,hmul2,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

end Goodman
end
end
