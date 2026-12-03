module

public import Goodman.Global.ZeroPairNine

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Complete degree-ten zero-pair inequalities when the exterior quotient
    has degree at most eight and first coefficient at most 1/2 of its constant. -/
theorem zero_pair_degree_ten_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hd : Q.natDegree ≤ 8)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hsmall : ‖Q.coeff 1‖ ≤ (1/2)*‖Q.coeff 0‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hdR : (Q.natDegree : ℝ) ≤ 8 := by exact_mod_cast hd
  have hs2 : ‖Q.coeff 1‖ ≤ 2*‖Q.coeff 0‖ := by
    linarith only [hsmall,norm_nonneg (Q.coeff 0)]
  have hh := zero_pair_newton_ratio_bounds P Q u (1/2) hf hE (by norm_num) hsmall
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
  have hthird' : ‖Q.coeff 3‖ ≤ 5*‖Q.coeff 0‖ := by
    nlinarith only [hthird,hDU,hDL,hsmall]
  have hfourth := exterior_fourth_small_first_linear Q (by omega) hE hs2
  have hfourth' : ‖Q.coeff 4‖ ≤ (27/2)*‖Q.coeff 0‖ := by
    linarith only [hfourth,hsmall]
  by_cases h5 : n = 5
  · subst n
    have h := zero_pair_transfer_row P Q u (1/2) 5 (27/2) hf hsmall (by norm_num) 3 hthird' hfourth'
    rw [hrow]
    norm_num [D,Nat.factorial] at h ⊢
    linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  by_cases h6 : n = 6
  · subst n
    have hb : (Q.natDegree.choose 5 : ℝ) ≤ 56 := by
      exact_mod_cast (show Q.natDegree.choose 5 ≤ 56 from (Nat.choose_le_choose 5 hd).trans (by decide))
    have hfifth := (exterior_polynomial_coeff Q hE 5).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg (Q.coeff 0)))
    have h := zero_pair_transfer_row P Q u (1/2) (27/2) 56 hf hsmall (by norm_num) 4 hfourth' hfifth
    rw [hrow]
    norm_num [D,Nat.factorial] at h ⊢
    linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  by_cases h7 : n = 7
  · subst n
    have hb5 : (Q.natDegree.choose 5 : ℝ) ≤ 56 := by
      exact_mod_cast (show Q.natDegree.choose 5 ≤ 56 from (Nat.choose_le_choose 5 hd).trans (by decide))
    have hb6 : (Q.natDegree.choose 6 : ℝ) ≤ 28 := by
      exact_mod_cast (show Q.natDegree.choose 6 ≤ 28 from (Nat.choose_le_choose 6 hd).trans (by decide))
    have h5' := (exterior_polynomial_coeff Q hE 5).trans (mul_le_mul_of_nonneg_right hb5 (norm_nonneg (Q.coeff 0)))
    have h6' := (exterior_polynomial_coeff Q hE 6).trans (mul_le_mul_of_nonneg_right hb6 (norm_nonneg (Q.coeff 0)))
    have h := zero_pair_transfer_row P Q u (1/2) 56 28 hf hsmall (by norm_num) 5 h5' h6'
    rw [hrow]
    norm_num [D,Nat.factorial] at h ⊢
    linarith only [h,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  have hn8 : 8 ≤ n := by omega
  have hb (j : ℕ) : ‖Q.coeff j‖ ≤ 70*‖Q.coeff 0‖ := by
    have hw : (Q.natDegree.choose j : ℝ) ≤ 70 := by
      exact_mod_cast (show Q.natDegree.choose j ≤ 70 from
        (Nat.choose_le_choose j hd).trans ((Nat.choose_le_middle j 8).trans (by decide)))
    exact (exterior_polynomial_coeff Q hE j).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg (Q.coeff 0)))
  have h := zero_pair_transfer_row P Q u (1/2) 70 70 hf hsmall (by norm_num) (n-2) (hb (n-2)) (hb (n-2+1))
  rw [show n-2+2 = n by omega] at h
  have hw1 := d_target_mono 2 1 8 n (by decide) (by decide) (by decide) hn8
  have hw2 := d_target_mono 2 2 8 n (by decide) (by decide) (by decide) hn8
  have hw1' : (160 : ℝ) ≤ D 2 1 n := by
    have he : D 2 1 8 = 160 := by norm_num [D,Nat.factorial]
    rw [he] at hw1
    exact hw1
  have hw2' : (84 : ℝ) ≤ D 2 2 n := by
    have he : D 2 2 8 = 84 := by norm_num [D,Nat.factorial]
    rw [he] at hw2
    exact hw2
  have hm1 := mul_le_mul_of_nonneg_right hw1' (norm_nonneg (P.coeff 1))
  have hm2 := mul_le_mul_of_nonneg_right hw2' (norm_nonneg (P.coeff 2))
  rw [hrow]
  linarith only [h,hm1,hm2,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

end Goodman
end
end
