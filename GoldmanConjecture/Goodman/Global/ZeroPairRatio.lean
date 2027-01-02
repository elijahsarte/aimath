module

public import Goodman.Global.ZeroPairFourthNewton

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Retain the first quotient coefficient instead of substituting the
    full degree bound into the two Newton identities. -/
theorem zero_pair_newton_ratio_bounds (P Q : Polynomial ℂ) (u : ℂ) (c : ℝ)
    (hf : P = X*(X-C u)*Q) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hc : 0 ≤ c) (hsmall : ‖Q.coeff 1‖ ≤ c*‖Q.coeff 0‖) :
    2*‖P.coeff 3‖ ≤ (c^2+(Q.natDegree : ℝ))*‖P.coeff 1‖+2*c*‖P.coeff 2‖ ∧
    6*‖P.coeff 4‖ ≤ (2*c^3+2*(Q.natDegree : ℝ))*‖P.coeff 1‖+
      (3*c^2+3*(Q.natDegree : ℝ))*‖P.coeff 2‖ := by
  by_cases hQ : Q = 0
  · have hP : P = 0 := by rw [hf,hQ,mul_zero]
    simp [hP,hQ]
  have h0 : Q.coeff 0 ≠ 0 := by
    intro h
    have he : Q.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,h]
    have hh := hE 0 ((mem_roots hQ).2 he)
    rw [norm_zero] at hh
    norm_num at hh
  let U := ‖Q.coeff 0‖
  let A := ‖P.coeff 1‖
  let B := ‖P.coeff 2‖
  let L := ‖Q.coeff 1‖
  let d : ℝ := Q.natDegree
  let N := 2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2
  let M := exteriorNewtonThree Q
  have hU : 0 < U := norm_pos_iff.mpr h0
  have hA : A = ‖u‖*U := by
    have h := congrArg norm (zero_pair_coefficients P Q u hf).1
    rw [norm_neg,norm_mul] at h
    exact h
  have hL : L ≤ c*U := hsmall
  have hB : U ≤ B+c*A := by
    have he : Q.coeff 0 = P.coeff 2+u*Q.coeff 1 := by
      rw [show P.coeff 2 = Q.coeff 0-u*Q.coeff 1 from (zero_pair_coefficients P Q u hf).2 0]
      ring
    have ht := norm_add_le (P.coeff 2) (u*Q.coeff 1)
    rw [← he,norm_mul] at ht
    change U ≤ B+‖u‖*L at ht
    have hh := mul_le_mul_of_nonneg_left hL (norm_nonneg u)
    nlinarith only [ht,hh,congrArg (fun x : ℝ => c*x) hA]
  have hN : ‖N‖ ≤ d*U^2 := exterior_second_newton Q hE
  have hM : ‖M‖ ≤ d*U^3 := exterior_third_newton Q hE
  have hB0 : 0 ≤ B := norm_nonneg _
  have hL0 : 0 ≤ L := norm_nonneg _
  have hcU : 0 ≤ c*U := mul_nonneg hc hU.le
  constructor
  · have ht := norm_sub_le (Q.coeff 1*(Q.coeff 0+P.coeff 2)) (u*N)
    have he : 2*Q.coeff 0*P.coeff 3 = Q.coeff 1*(Q.coeff 0+P.coeff 2)-u*N :=
      zero_pair_newton_identity P Q u hf
    rw [← he] at ht
    simp only [norm_mul] at ht
    norm_num at ht
    change 2*U*‖P.coeff 3‖ ≤ L*‖Q.coeff 0+P.coeff 2‖+‖u‖*‖N‖ at ht
    have hsum : ‖Q.coeff 0+P.coeff 2‖ ≤ U+B := norm_add_le _ _
    have hprod := mul_le_mul hL hsum (norm_nonneg _) hcU
    have hscale := mul_le_mul_of_nonneg_left hN (norm_nonneg u)
    have hA' := congrArg (fun x : ℝ => d*U*x) hA
    have hb := mul_le_mul_of_nonneg_left hB hcU
    change 2*‖P.coeff 3‖ ≤ (c^2+d)*A+2*c*B
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hU
    nlinarith only [ht,hprod,hscale,hA',hb,hlt]
  · have ht := norm_sub_le ((2*Q.coeff 0+P.coeff 2)*Q.coeff 1^2+3*P.coeff 2*N) (2*u*M)
    have he : 6*Q.coeff 0^2*P.coeff 4 = (2*Q.coeff 0+P.coeff 2)*Q.coeff 1^2+3*P.coeff 2*N-2*u*M :=
      zero_pair_fourth_newton_identity P Q u hf
    rw [← he] at ht
    have ht1 := norm_add_le ((2*Q.coeff 0+P.coeff 2)*Q.coeff 1^2) (3*P.coeff 2*N)
    have ht2 := norm_add_le (2*Q.coeff 0) (P.coeff 2)
    simp only [norm_mul,norm_pow] at ht ht1 ht2
    norm_num at ht ht1 ht2
    change 6*U^2*‖P.coeff 4‖ ≤ _ + 2*‖u‖*‖M‖ at ht
    change _ ≤ ‖2*Q.coeff 0+P.coeff 2‖*L^2+3*B*‖N‖ at ht1
    change ‖2*Q.coeff 0+P.coeff 2‖ ≤ 2*U+B at ht2
    have hL2 : L^2 ≤ c^2*U^2 := by
      have hh := mul_le_mul hL hL hL0 hcU
      nlinarith only [hh]
    have hs1 := mul_le_mul ht2 hL2 (sq_nonneg L) (show 0 ≤ 2*U+B by linarith only [hU,hB0])
    have hs2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 3*B by positivity)
    have hs3 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*‖u‖ by positivity)
    have hA' := congrArg (fun x : ℝ => 2*d*U^2*x) hA
    have hb := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*c^2*U^2 by positivity)
    change 6*‖P.coeff 4‖ ≤ (2*c^3+2*d)*A+(3*c^2+3*d)*B
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0 < U^2 by positivity)
    nlinarith only [ht,ht1,hs1,hs2,hs3,hA',hb,hlt]

/-- A new sextic class, without restrictions on u or the fifth coefficient. -/
theorem bivalent_sextic_small_quotient_first_goodman (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hv : AtMostValent 2 P.eval) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hsmall : ‖Q.coeff 1‖ ≤ (12/5 : ℝ)*‖Q.coeff 0‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hdQ : Q.natDegree = 4 := by
    have h := zero_pair_quotient_degree P Q u hf hP
    omega
  have h0 : P.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,hf]; simp
  have hh := zero_pair_newton_ratio_bounds P Q u (12/5) hf hE (by norm_num) hsmall
  rw [hdQ] at hh
  norm_num at hh
  by_cases h3 : n = 3
  · subst n
    have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he]
    linarith only [hh.1,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  by_cases h4 : n = 4
  · subst n
    have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he]
    linarith only [hh.2,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]
  exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
