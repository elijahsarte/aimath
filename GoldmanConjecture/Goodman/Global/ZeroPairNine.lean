module

public import Goodman.Global.ZeroPairExtended

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Transfer two exterior quotient bounds to a zero-pair coefficient,
    retaining the bound on the first quotient coefficient. -/
theorem zero_pair_transfer_row (P Q : Polynomial ℂ) (u : ℂ) (c L M : ℝ)
    (hf : P = X*(X-C u)*Q) (hsmall : ‖Q.coeff 1‖ ≤ c*‖Q.coeff 0‖)
    (hL : 0 ≤ L) (j : ℕ) (hj : ‖Q.coeff j‖ ≤ L*‖Q.coeff 0‖)
    (hj1 : ‖Q.coeff (j+1)‖ ≤ M*‖Q.coeff 0‖) :
    ‖P.coeff (j+2)‖ ≤ (L*c+M)*‖P.coeff 1‖+L*‖P.coeff 2‖ := by
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have hU := zero_pair_constant_ratio P Q u c hf hsmall
  have ht := norm_sub_le (Q.coeff j) (u*Q.coeff (j+1))
  rw [← (zero_pair_coefficients P Q u hf).2 j,norm_mul] at ht
  have hscale := mul_le_mul_of_nonneg_left hj1 (norm_nonneg u)
  have hA' := congrArg (fun x : ℝ => M*x) hA
  have hU' := mul_le_mul_of_nonneg_left hU hL
  nlinarith only [ht,hscale,hA',hU',hj]

/-- Complete degree-nine zero-pair inequalities when the exterior quotient
    has degree at most seven and first coefficient at most 3/2 of its constant. -/
theorem zero_pair_degree_nine_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree ≤ 7)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hsmall : ‖Q.coeff 1‖ ≤ (3/2)*‖Q.coeff 0‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hdR : (Q.natDegree : ℝ) ≤ 7 := by exact_mod_cast hd
  have hs2 : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖ := by
    linarith only [hsmall,norm_nonneg (Q.coeff 0)]
  have hh := zero_pair_newton_ratio_bounds P Q u (3/2) hf hE (by norm_num) hsmall
  norm_num at hh
  have hDA := mul_le_mul_of_nonneg_right hdR (norm_nonneg (P.coeff 1))
  have hDB := mul_le_mul_of_nonneg_right hdR (norm_nonneg (P.coeff 2))
  have hrow : bound 2 n P.coeff = D 2 1 n*‖P.coeff 1‖+D 2 2 n*‖P.coeff 2‖ := by
    norm_num [bound,Finset.sum_range_succ]
  by_cases h3 : n = 3
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    nlinarith only [hh.1,hDA,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  by_cases h4 : n = 4
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    nlinarith only [hh.2,hDA,hDB,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  have hthird := exterior_third_two_coefficient_bound Q hE hs2
  have hDU := mul_le_mul_of_nonneg_right hdR (norm_nonneg (Q.coeff 0))
  have hDL := mul_le_mul_of_nonneg_right hdR (norm_nonneg (Q.coeff 1))
  have hthird' : ‖Q.coeff 3‖ ≤ (103/12)*‖Q.coeff 0‖ := by
    nlinarith only [hthird,hDU,hDL,hsmall]
  have hfourth := exterior_fourth_small_first_linear Q (by omega) hE hs2
  have hfourth' : ‖Q.coeff 4‖ ≤ (41/2)*‖Q.coeff 0‖ := by
    linarith only [hfourth,hsmall]
  by_cases h5 : n = 5
  · subst n
    have h := zero_pair_transfer_row P Q u (3/2) (103/12) (41/2) hf hsmall (by norm_num) 3 hthird' hfourth'
    rw [hrow]
    norm_num [D,Nat.factorial] at h ⊢
    linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  by_cases h6 : n = 6
  · subst n
    have hb : (Q.natDegree.choose 5 : ℝ) ≤ 21 := by
      exact_mod_cast (show Q.natDegree.choose 5 ≤ 21 from (Nat.choose_le_choose 5 hd).trans (by decide))
    have hfifth := (exterior_polynomial_coeff Q hE 5).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0)))
    have h := zero_pair_transfer_row P Q u (3/2) (41/2) 21 hf hsmall (by norm_num) 4 hfourth' hfifth
    rw [hrow]
    norm_num [D,Nat.factorial] at h ⊢
    linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  have hn7 : 7 ≤ n := by omega
  have hb (j : ℕ) : ‖Q.coeff j‖ ≤ 35*‖Q.coeff 0‖ := by
    have hw : (Q.natDegree.choose j : ℝ) ≤ 35 := by
      exact_mod_cast (show Q.natDegree.choose j ≤ 35 from
        (Nat.choose_le_choose j hd).trans ((Nat.choose_le_middle j 7).trans (by decide)))
    exact (exterior_polynomial_coeff Q hE j).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg (Q.coeff 0)))
  have h := zero_pair_transfer_row P Q u (3/2) 35 35 hf hsmall (by norm_num) (n-2) (hb (n-2)) (hb (n-2+1))
  rw [show n-2+2 = n by omega] at h
  have hw1 := d_target_mono 2 1 7 n (by decide) (by decide) (by decide) hn7
  have hw2 := d_target_mono 2 2 7 n (by decide) (by decide) (by decide) hn7
  have hw1' : (105 : ℝ) ≤ D 2 1 n := by
    have he : D 2 1 7 = 105 := by norm_num [D,Nat.factorial]
    rw [he] at hw1
    exact hw1
  have hw2' : (56 : ℝ) ≤ D 2 2 n := by
    have he : D 2 2 7 = 56 := by norm_num [D,Nat.factorial]
    rw [he] at hw2
    exact hw2
  have hm1 := mul_le_mul_of_nonneg_right hw1' (norm_nonneg (P.coeff 1))
  have hm2 := mul_le_mul_of_nonneg_right hw2' (norm_nonneg (P.coeff 2))
  rw [hrow]
  linarith only [h,hm1,hm2,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

end Goodman
end
end
