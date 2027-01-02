module

public import Goodman.Global.PolarGap
public import Goodman.Global.SaturatedNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The polar weighted envelope is dominated by the ordinary envelope
    for degree one more than the polar degree. -/
theorem polar_choose_comparison (d m j : ℕ) (hm : m < d) (hj : j ≤ m) :
    (m.choose j : ℝ)*(d : ℝ) ≤ ((d-j : ℕ) : ℝ)*((m+1).choose j : ℝ) := by
  have he : (m.choose j : ℝ)*((m : ℝ)+1) = ((m+1).choose j : ℝ)*((m : ℝ)+1-j) := by
    have h := Nat.choose_mul_succ_eq m j
    have hh : (m.choose j : ℝ)*((m+1 : ℕ) : ℝ) = ((m+1).choose j : ℝ)*((m+1-j : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : j ≤ m+1)] at hh
    push_cast at hh
    exact hh
  have hc : (m.choose j : ℝ) ≤ ((m+1).choose j : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose j (show m ≤ m+1 by omega))
  have ht : (m : ℝ)+1 ≤ d := by exact_mod_cast (show m+1 ≤ d by omega)
  rw [Nat.cast_sub (by omega : j ≤ d)]
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ht)]

/-- Replace a possibly enormous exterior degree by one more than the
    actual polar degree for all nonleading coefficients. -/
theorem exterior_polar_nonleading_bound (Q : Polynomial ℂ)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖) (j : ℕ) (hj : j < Q.natDegree) :
    ‖Q.coeff j‖ ≤ (((exteriorPolar Q).natDegree+1).choose j : ℝ)*‖Q.coeff 0‖ := by
  let m := (exteriorPolar Q).natDegree
  have hm : m < Q.natDegree := by
    have h := exterior_polar_degree_le Q
    change m ≤ Q.natDegree-1 at h
    omega
  have h := exterior_polar_weighted_bound Q hE j hj
  change ((Q.natDegree-j : ℕ) : ℝ)*‖Q.coeff j‖ ≤ (m.choose j : ℝ)*Q.natDegree*‖Q.coeff 0‖ at h
  have hpos : 0 < ((Q.natDegree-j : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q.natDegree-j by omega)
  by_cases hJ : j ≤ m
  · have hc := polar_choose_comparison Q.natDegree m j hm hJ
    have ht := mul_le_mul_of_nonneg_right hc (norm_nonneg (Q.coeff 0))
    change ‖Q.coeff j‖ ≤ ((m+1).choose j : ℝ)*‖Q.coeff 0‖
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hpos
    nlinarith only [h,ht,hlt]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hJ),Nat.cast_zero,zero_mul,zero_mul] at h
    have hz : ‖Q.coeff j‖ ≤ 0 := by
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos hpos (lt_of_not_ge hn))
    exact hz.trans (by positivity)

/-- Saturated-origin polynomials with bounded polar degree satisfy every
    Goodman row, regardless of their total degree. -/
theorem saturated_origin_polar_gap_goodman (P Q : Polynomial ℂ) (p : ℕ)
    (hp : 0 < p) (hv : AtMostValent p P.eval) (hf : P = X^p*Q)
    (hm : (exteriorPolar Q).natDegree < 2*p) (n : ℕ) (hn : p < n) :
    ‖P.coeff n‖ ≤ bound p n P.coeff := by
  have hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖ := by
    apply saturated_fiber_quotient_exterior P Q p hv 0 0
    · simp [disk]
    · simpa using hf
  have hlow : ∀ j < p, P.coeff j = 0 := (Polynomial.X_pow_dvd_iff).1 ⟨Q,hf⟩
  have he : bound p n P.coeff = D p p n*‖P.coeff p‖ := by
    unfold bound
    rw [Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr (by omega))]
    · rw [show p-1+1 = p by omega]
    · intro j hj hne
      have hjp : j+1 < p := by have hh := Finset.mem_range.mp hj; omega
      rw [hlow _ hjp,norm_zero,mul_zero]
  let j := n-p
  have hj : 0 < j := by dsimp [j]; omega
  have hindex : p+j = n := by dsimp [j]; omega
  have hc (k : ℕ) : P.coeff (p+k) = Q.coeff k := by rw [hf,Nat.add_comm p k,coeff_X_pow_mul]
  have hc0 : P.coeff p = Q.coeff 0 := by simpa only [add_zero] using hc 0
  have hcj : P.coeff n = Q.coeff j := by simpa only [hindex] using hc j
  have hsym := Nat.choose_symm (n := n+p-1) (k := 2*p-1) (by omega)
  rw [show n+p-1-(2*p-1) = j by dsimp [j]; omega] at hsym
  rw [he,hc0,hcj,d_diagonal_eq_choose hp hn,← hsym]
  by_cases hJ : j < Q.natDegree
  · have hh := exterior_polar_nonleading_bound Q hE j hJ
    have hchoose : (((exteriorPolar Q).natDegree+1).choose j : ℝ) ≤ ((n+p-1).choose j : ℝ) := by
      exact_mod_cast (Nat.choose_le_choose j (show (exteriorPolar Q).natDegree+1 ≤ n+p-1 by omega))
    exact hh.trans (mul_le_mul_of_nonneg_right hchoose (norm_nonneg _))
  · by_cases heq : j = Q.natDegree
    · have hh := exterior_polynomial_coeff Q hE j
      rw [← heq,Nat.choose_self,Nat.cast_one,one_mul] at hh
      have hchoose : (1 : ℝ) ≤ ((n+p-1).choose j : ℝ) := by
        exact_mod_cast (Nat.choose_pos (show j ≤ n+p-1 by dsimp [j]; omega))
      exact hh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hchoose (norm_nonneg (Q.coeff 0)))
    · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j by omega),norm_zero]
      positivity

/-- Explicit coefficient gap form, without a bound on total degree. -/
theorem saturated_origin_high_gap_goodman (P Q : Polynomial ℂ) (p m : ℕ)
    (hp : 0 < p) (hv : AtMostValent p P.eval) (hf : P = X^p*Q)
    (hm : m < 2*p) (hd : m < Q.natDegree) (hnz : Q.coeff m ≠ 0)
    (hgap : ∀ k, m < k → k < Q.natDegree → Q.coeff k = 0)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  apply saturated_origin_polar_gap_goodman P Q p hp hv hf _ n hn
  rw [exterior_polar_degree_gap Q m hd hnz hgap]
  exact hm

end Goodman
end
end
