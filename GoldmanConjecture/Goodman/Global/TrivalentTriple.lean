module

public import Goodman.Global.TrivalentZeroFibers
public import Goodman.Global.SaturatedTuple

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Retain the square of the first quotient ratio in the second Newton bound. -/
theorem exterior_second_ratio_bound (Q : Polynomial ℂ) (c : ℝ)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (hc : 0 ≤ c)
    (hs : ‖Q.coeff 1‖ ≤ c*‖Q.coeff 0‖) :
    2*‖Q.coeff 2‖ ≤ (c^2+(Q.natDegree : ℝ))*‖Q.coeff 0‖ := by
  by_cases h0 : ‖Q.coeff 0‖ = 0
  · have hh := exterior_polynomial_coeff Q hE 2
    rw [h0,mul_zero] at hh
    rw [h0,mul_zero]
    linarith only [hh]
  have hU : 0 < ‖Q.coeff 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hn := exterior_second_newton Q hE
  have ht := norm_add_le (2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2) (Q.coeff 1^2)
  rw [show 2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2+Q.coeff 1^2 = 2*Q.coeff 0*Q.coeff 2 by ring] at ht
  simp only [norm_mul,norm_pow] at ht
  norm_num at ht
  have hsq := mul_le_mul hs hs (norm_nonneg _) (mul_nonneg hc hU.le)
  by_contra h
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hU
  nlinarith only [hn,ht,hsq,hh]

/-- Exact low-jet identities for a zero fiber with three nodes. -/
theorem triple_zero_coefficients (P Q : Polynomial ℂ) (u v : ℂ)
    (hf : P = X*(X-C u)*(X-C v)*Q) :
    P.coeff 1 = u*v*Q.coeff 0 ∧
    P.coeff 2 = -(u+v)*Q.coeff 0+u*v*Q.coeff 1 ∧
    P.coeff 3 = Q.coeff 0-(u+v)*Q.coeff 1+u*v*Q.coeff 2 ∧
    P.coeff 4 = Q.coeff 1-(u+v)*Q.coeff 2+u*v*Q.coeff 3 := by
  let R := (X-C v)*Q
  have hf' : P = X*(X-C u)*R := by rw [hf]; dsimp only [R]; ring
  have hR0 : R.coeff 0 = -(v*Q.coeff 0) := by
    dsimp only [R]
    rw [sub_mul,coeff_sub,mul_comm X Q,coeff_mul_X_zero,coeff_C_mul,zero_sub]
  have hR (j : ℕ) : R.coeff (j+1) = Q.coeff j-v*Q.coeff (j+1) := by
    dsimp only [R]
    rw [sub_mul,coeff_sub,mul_comm X Q,coeff_mul_X,coeff_C_mul]
  have hh := zero_pair_coefficients P R u hf'
  refine ⟨?_,?_,?_,?_⟩
  · rw [hh.1,hR0]; ring
  · rw [show P.coeff 2 = R.coeff 0-u*R.coeff 1 from hh.2 0,hR0,hR 0]; ring
  · rw [show P.coeff 3 = R.coeff 1-u*R.coeff 2 from hh.2 1,hR 0,hR 1]; ring
  · rw [show P.coeff 4 = R.coeff 2-u*R.coeff 3 from hh.2 2,hR 1,hR 2]; ring

/-- A trivalent degree-seven first row with three zero-fiber nodes and a
    small first exterior quotient coefficient. -/
theorem trivalent_triple_zero_fourth (P Q : Polynomial ℂ) (u v : ℂ)
    (hf : P = X*(X-C u)*(X-C v)*Q) (hd : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hs : ‖Q.coeff 1‖ ≤ (13/10 : ℝ)*‖Q.coeff 0‖) :
    ‖P.coeff 4‖ ≤ bound 3 4 P.coeff := by
  have hc := triple_zero_coefficients P Q u v hf
  let A := ‖P.coeff 1‖
  let B := ‖P.coeff 2‖
  let C0 := ‖P.coeff 3‖
  let U := ‖Q.coeff 0‖
  let S := ‖u+v‖
  let T := ‖u*v‖
  have hA : A = T*U := by
    change ‖P.coeff 1‖ = ‖u*v‖*‖Q.coeff 0‖
    rw [hc.1,norm_mul]
  have hL : ‖Q.coeff 1‖ ≤ (13/10 : ℝ)*U := hs
  have hq2 := exterior_second_ratio_bound Q (13/10) hE (by norm_num) hs
  rw [hd] at hq2
  norm_num at hq2
  have h2 : ‖Q.coeff 2‖ ≤ (569/200 : ℝ)*U := by
    change 2*‖Q.coeff 2‖ ≤ (569/100 : ℝ)*U at hq2
    linarith only [hq2]
  have h3 := exterior_polynomial_coeff Q hE 3
  rw [hd] at h3
  norm_num [Nat.choose] at h3
  change ‖Q.coeff 3‖ ≤ 4*U at h3
  have hS0 : 0 ≤ S := norm_nonneg _
  have hT0 : 0 ≤ T := norm_nonneg _
  have hB : S*U ≤ B+(13/10 : ℝ)*A := by
    have he : (u+v)*Q.coeff 0 = u*v*Q.coeff 1-P.coeff 2 := by rw [hc.2.1]; ring
    have ht := norm_sub_le (u*v*Q.coeff 1) (P.coeff 2)
    rw [← he,norm_mul,norm_mul] at ht
    change S*U ≤ T*‖Q.coeff 1‖+B at ht
    have hh := mul_le_mul_of_nonneg_left hL hT0
    nlinarith only [ht,hh,hA]
  have hU : U ≤ C0+(13/10 : ℝ)*B+(907/200 : ℝ)*A := by
    have he : Q.coeff 0 = P.coeff 3+(u+v)*Q.coeff 1-u*v*Q.coeff 2 := by
      rw [hc.2.2.1]; ring
    have ht := norm_sub_le (P.coeff 3+(u+v)*Q.coeff 1) (u*v*Q.coeff 2)
    rw [← he,norm_mul] at ht
    have ht' := norm_add_le (P.coeff 3) ((u+v)*Q.coeff 1)
    rw [norm_mul] at ht'
    change U ≤ ‖P.coeff 3+(u+v)*Q.coeff 1‖+T*‖Q.coeff 2‖ at ht
    change ‖P.coeff 3+(u+v)*Q.coeff 1‖ ≤ C0+S*‖Q.coeff 1‖ at ht'
    have hSL := mul_le_mul_of_nonneg_left hL hS0
    have hT2 := mul_le_mul_of_nonneg_left h2 hT0
    nlinarith only [ht,ht',hSL,hT2,hA,hB]
  have ht := norm_add_le (Q.coeff 1-(u+v)*Q.coeff 2) (u*v*Q.coeff 3)
  rw [← hc.2.2.2,norm_mul] at ht
  have ht' := norm_sub_le (Q.coeff 1) ((u+v)*Q.coeff 2)
  rw [norm_mul] at ht'
  change ‖P.coeff 4‖ ≤ ‖Q.coeff 1-(u+v)*Q.coeff 2‖+T*‖Q.coeff 3‖ at ht
  change ‖Q.coeff 1-(u+v)*Q.coeff 2‖ ≤ ‖Q.coeff 1‖+S*‖Q.coeff 2‖ at ht'
  have hS2 := mul_le_mul_of_nonneg_left h2 hS0
  have hT3 := mul_le_mul_of_nonneg_left h3 hT0
  have hrow : bound 3 4 P.coeff = 14*A+14*B+6*C0 := by
    dsimp only [A,B,C0]
    norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
  rw [hrow]
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC0 : 0 ≤ C0 := norm_nonneg _
  nlinarith only [ht,ht',hL,hS2,hT3,hU,hB,hA,hA0,hB0,hC0]

/-- Combine the triple-zero first row with the certified trivalent tail. -/
theorem trivalent_seven_triple_zero_goodman (P Q : Polynomial ℂ) (u v : ℂ)
    (hd : P.natDegree = 7) (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hf : P = X*(X-C u)*(X-C v)*Q) (hdQ : Q.natDegree = 4)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hs : ‖Q.coeff 1‖ ≤ (13/10 : ℝ)*‖Q.coeff 0‖)
    (n : ℕ) (hn : 3 < n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases h : n = 4
  · subst n
    exact trivalent_triple_zero_fourth P Q u v hf hdQ hE hs
  exact trivalent_seven_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
