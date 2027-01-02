module

public import Goodman.Global.ZeroPairNewton

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Newton cancellation gives the third Goodman row whenever the second
    zero is sufficiently large relative to the first two coefficients. -/
theorem sextic_zero_pair_relative_third (P Q : Polynomial ℂ) (u : ℂ)
    (hd : P.natDegree = 6) (hf : P = X*(X-C u)*Q)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hu : u ≠ 0)
    (hr : 2*‖P.coeff 1‖ ≤ ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖)) :
    ‖P.coeff 3‖ ≤ 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hdQ : Q.natDegree = 4 := by
    have h := zero_pair_quotient_degree P Q u hf hP
    omega
  have hh := zero_pair_newton_third P Q u hf hE
  rw [hdQ] at hh
  norm_num at hh
  have hA := congrArg norm (zero_pair_coefficients P Q u hf).1
  rw [norm_neg,norm_mul] at hA
  have hU : 2*‖Q.coeff 0‖ ≤ 3*‖P.coeff 1‖+2*‖P.coeff 2‖ := by
    by_contra h
    have ht := mul_lt_mul_of_pos_left (lt_of_not_ge h) (norm_pos_iff.mpr hu)
    nlinarith only [ht,hr,hA]
  linarith only [hh,hU]

/-- Full sextic rows on an enlarged relative annulus. The fourth row
    follows either from the half-radius zero bound or the balanced row. -/
theorem bivalent_sextic_relative_zero_goodman (P : Polynomial ℂ) (hd : P.natDegree = 6)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (ha : ∀ u : ℂ, u ≠ 0 → P.eval u = 0 → ‖u‖ < 1 →
      2*‖P.coeff 1‖ ≤ ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖) ∧
      ((1/2 : ℝ) ≤ ‖u‖ ∨ ‖P.coeff 1‖ ≤ ‖P.coeff 2‖))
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
      have hh := sextic_zero_pair_relative_third P Q u hd hf hE hu0 (ha u hu0 hroot hu).1
      have he : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [he]
      exact hh
  · by_cases h4 : n = 4
    · subst n
      by_cases hb : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖
      · exact bivalent_sextic_fourth_pair_region P hd h0 hv hb
      · apply bivalent_sextic_fourth_annular_zeros P hd h0 hv
        intro u hu0 he hu
        exact (ha u hu0 he hu).2.resolve_right hb
    · exact bivalent_sextic_goodman_from_five P hd h0 hv n (by omega)

/-- A convenient corollary: with balanced low coefficients the entire
    sextic sequence follows already at zero radius two fifths. -/
theorem bivalent_sextic_balanced_two_fifths_goodman (P : Polynomial ℂ)
    (hd : P.natDegree = 6) (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (hb : ‖P.coeff 1‖ ≤ ‖P.coeff 2‖)
    (ha : ∀ u : ℂ, u ≠ 0 → P.eval u = 0 → ‖u‖ < 1 → (2/5 : ℝ) ≤ ‖u‖)
    (n : ℕ) (hn : 2 < n) : ‖P.coeff n‖ ≤ bound 2 n P.coeff := by
  apply bivalent_sextic_relative_zero_goodman P hd h0 hv _ n hn
  intro u hu0 he hu
  have hr := ha u hu0 he hu
  have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ 3*‖P.coeff 1‖+2*‖P.coeff 2‖ by positivity)
  exact ⟨by nlinarith only [hh,hb], Or.inr hb⟩

end Goodman
end
end
