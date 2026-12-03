module

public import Goodman.Global.ExteriorThirdNewton
public import Goodman.Global.SexticZeroPairRegion

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Cancellation of the third quotient coefficient in a saturated zero pair. -/
theorem zero_pair_fourth_newton_identity (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) :
    6*Q.coeff 0^2*P.coeff 4 = (2*Q.coeff 0+P.coeff 2)*Q.coeff 1^2 +
      3*P.coeff 2*(2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2)-2*u*exteriorNewtonThree Q := by
  have hc := zero_pair_coefficients P Q u hf
  have h2 : P.coeff 2 = Q.coeff 0-u*Q.coeff 1 := hc.2 0
  have h4 : P.coeff 4 = Q.coeff 2-u*Q.coeff 3 := hc.2 2
  rw [h2,h4]
  unfold exteriorNewtonThree
  ring

/-- A fourth coefficient bound using only the first two coefficients, the
    exterior quotient constant, and its degree. -/
theorem zero_pair_fourth_newton_bound (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) :
    6*‖P.coeff 4‖ ≤ (Q.natDegree : ℝ)^2*(2*‖Q.coeff 0‖+‖P.coeff 2‖) +
      3*(Q.natDegree : ℝ)*‖P.coeff 2‖+2*(Q.natDegree : ℝ)*‖P.coeff 1‖ := by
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
  have hL : L ≤ d*U := by
    have h := exterior_polynomial_coeff Q hE 1
    rw [Nat.choose_one_right] at h
    exact h
  have hN : ‖N‖ ≤ d*U^2 := exterior_second_newton Q hE
  have hM : ‖M‖ ≤ d*U^3 := exterior_third_newton Q hE
  have ht := norm_sub_le ((2*Q.coeff 0+P.coeff 2)*Q.coeff 1^2+3*P.coeff 2*N) (2*u*M)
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
  have hL2 : L^2 ≤ d^2*U^2 := by
    have hh := mul_le_mul hL hL (show 0 ≤ L by dsimp [L]; positivity) (show 0 ≤ d*U by dsimp [d,U]; positivity)
    nlinarith only [hh]
  have hs1 := mul_le_mul ht2 hL2 (show 0 ≤ L^2 by positivity) (show 0 ≤ 2*U+B by dsimp [U,B]; positivity)
  have hs2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 3*B by dsimp [B]; positivity)
  have hs3 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*‖u‖ by positivity)
  have hA' := congrArg (fun x : ℝ => 2*d*U^2*x) hA
  change 6*‖P.coeff 4‖ ≤ d^2*(2*U+B)+3*d*B+2*d*A
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0 < U^2 by positivity)
  nlinarith only [ht,ht1,hs1,hs2,hs3,hA',hlt]

/-- The fourth sextic row follows from the same relative-zero condition
    as the third. The extra balance or half-radius assumption is unnecessary. -/
theorem sextic_zero_pair_relative_fourth (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hu : u ≠ 0)
    (hr : 2*‖P.coeff 1‖ ≤ ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖)) :
    ‖P.coeff 4‖ ≤ 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hdQ : Q.natDegree = 4 := by
    have h := zero_pair_quotient_degree P Q u hf hP
    omega
  have hh := zero_pair_fourth_newton_bound P Q u hf hE
  rw [hdQ] at hh
  norm_num at hh
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have hU : 2*‖Q.coeff 0‖ ≤ 3*‖P.coeff 1‖+2*‖P.coeff 2‖ := by
    by_contra h
    have ht := mul_lt_mul_of_pos_left (lt_of_not_ge h) (norm_pos_iff.mpr hu)
    nlinarith only [ht,hr,hA]
  linarith only [hh,hU,norm_nonneg (P.coeff 1),norm_nonneg (P.coeff 2)]

/-- Complete sextic rows under the relative zero condition alone. -/
theorem bivalent_sextic_relative_zero_complete (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (ha : ∀ u : ℂ, u ≠ 0 → P.eval u = 0 → ‖u‖ < 1 →
      2*‖P.coeff 1‖ ≤ ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖))
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h1 : P.coeff 1 = 0
  · exact bivalent_sextic_goodman_critical_origin P hd h0 h1 hv n hn
  rcases bivalent_zero_fiber_split P h0 hv with ⟨R,hR,hE⟩ | ⟨u,Q,hu,hf,hE⟩
  · exact bivalent_sextic_simple_zero_goodman P R hd h0 hv hR hE n hn
  · have hu0 : u ≠ 0 := by
      intro he
      apply h1
      rw [(zero_pair_coefficients P Q u hf).1,he,zero_mul,neg_zero]
    have hroot : P.eval u = 0 := by simp [hf]
    have hr := ha u hu0 hroot hu
    by_cases h3 : n = 3
    · subst n
      have hh := sextic_zero_pair_relative_third P Q u hd hf hE hu0 hr
      have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [he]
      exact hh
    · by_cases h4 : n = 4
      · subst n
        have hh := sextic_zero_pair_relative_fourth P Q u hd hf hE hu0 hr
        have he : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
          norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
        rw [he]
        exact hh
      · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
