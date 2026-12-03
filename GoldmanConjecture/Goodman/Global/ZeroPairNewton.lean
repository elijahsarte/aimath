module

public import Goodman.Global.ExteriorNewton

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The second Newton sum cancels the quadratic quotient term in a
    saturated zero-pair fiber. No restriction on the degree is needed. -/
theorem zero_pair_newton_identity (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) :
    2*Q.coeff 0*P.coeff 3 = Q.coeff 1*(Q.coeff 0+P.coeff 2) -
      u*(2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2) := by
  have hc := zero_pair_coefficients P Q u hf
  have h3 : P.coeff 3 = Q.coeff 1-u*Q.coeff 2 := hc.2 1
  have h2 : P.coeff 2 = Q.coeff 0-u*Q.coeff 1 := hc.2 0
  rw [h3,h2]
  ring

/-- Exterior Newton cancellation bounds the third coefficient in terms
    of the first two coefficients and the constant of the exterior quotient. -/
theorem zero_pair_newton_third (P Q : Polynomial ℂ) (u : ℂ)
    (hf : P = X*(X-C u)*Q) (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) :
    2*‖P.coeff 3‖ ≤ (Q.natDegree : ℝ)*(‖Q.coeff 0‖+‖P.coeff 1‖+‖P.coeff 2‖) := by
  by_cases hQ : Q = 0
  · have hP : P = 0 := by rw [hf,hQ,mul_zero]
    simp [hP,hQ]
  have h0 : Q.coeff 0 ≠ 0 := by
    intro h
    have he : Q.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero,h]
    have hh := hE 0 ((mem_roots hQ).2 he)
    rw [norm_zero] at hh
    norm_num at hh
  have hpos : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr h0
  have hc := zero_pair_coefficients P Q u hf
  have hA := congrArg norm hc.1
  rw [norm_neg,norm_mul] at hA
  have h1 := exterior_polynomial_coeff Q hE 1
  rw [Nat.choose_one_right] at h1
  have hN := exterior_second_newton Q hE
  have htri := norm_sub_le (Q.coeff 1*(Q.coeff 0+P.coeff 2))
    (u*(2*Q.coeff 0*Q.coeff 2-Q.coeff 1^2))
  rw [← zero_pair_newton_identity P Q u hf] at htri
  simp only [norm_mul] at htri
  norm_num at htri
  have hsum := norm_add_le (Q.coeff 0) (P.coeff 2)
  have hprod := mul_le_mul h1 hsum (norm_nonneg _) (show 0 ≤ (Q.natDegree : ℝ)*‖Q.coeff 0‖ by positivity)
  have hscale := mul_le_mul_of_nonneg_left hN (norm_nonneg u)
  have hA' := congrArg (fun x : ℝ => (Q.natDegree : ℝ)*‖Q.coeff 0‖*x) hA
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hpos
  nlinarith only [htri,hprod,hscale,hA',hlt]

/-- If the second zero has modulus at least 2/3, the sextic third row
    follows from Newton cancellation and the first coefficient identity. -/
theorem bivalent_sextic_zero_pair_annular_third (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hr : (2/3 : ℝ) ≤ ‖u‖) :
    ‖P.coeff 3‖ ≤ 5*‖P.coeff 1‖+2*‖P.coeff 2‖ := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hdQ : Q.natDegree = 4 := by
    have h := zero_pair_quotient_degree P Q u hf hP
    omega
  have h := zero_pair_newton_third P Q u hf hE
  rw [hdQ] at h
  norm_num at h
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have ht := mul_le_mul_of_nonneg_right hr (norm_nonneg (Q.coeff 0))
  nlinarith only [h,hA,ht]

/-- Complete sextic result when all nonzero interior zeros are in the
    outer annulus, including the simple and critical origin cases. -/
theorem bivalent_sextic_outer_zero_goodman (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (ha : ∀ u : ℂ, u ≠ 0 → P.eval u = 0 → ‖u‖ < 1 → (2/3 : ℝ) ≤ ‖u‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  by_cases h1 : P.coeff 1 = 0
  · exact bivalent_sextic_goodman_critical_origin P hd h0 h1 hv n hn
  by_cases h3 : n = 3
  · subst n
    rcases bivalent_zero_fiber_split P h0 hv with ⟨R,hR,hE⟩ | ⟨u,Q,hu,hf,hE⟩
    · exact bivalent_sextic_simple_zero_goodman P R hd h0 hv hR hE 3 (by decide)
    · have hu0 : u ≠ 0 := by
        intro he
        apply h1
        rw [(zero_pair_coefficients P Q u hf).1,he,zero_mul,neg_zero]
      have hroot : P.eval u = 0 := by simp [hf]
      have hr := ha u hu0 hroot hu
      have hh := bivalent_sextic_zero_pair_annular_third P Q u hd hf hE hr
      have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [he]
      linarith only [hh,norm_nonneg (P.coeff 2)]
  · by_cases h4 : n = 4
    · subst n
      apply bivalent_sextic_fourth_annular_zeros P hd h0 hv
      intro u hu0 he hu
      exact (by norm_num : (1/2 : ℝ) ≤ 2/3).trans (ha u hu0 he hu)
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

end Goodman
end
end
