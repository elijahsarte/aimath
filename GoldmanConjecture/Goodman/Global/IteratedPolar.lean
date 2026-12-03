module

public import Goodman.Global.SaturatedPolarGap

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Repeated reflected derivatives remove successive leading terms. -/
def exteriorPolarIter : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, Q => Q
  | r+1, Q => exteriorPolarIter r (exteriorPolar Q)

/-- A binomial envelope on the exterior polar transfers to the original
    polynomial with only one additional unit of binomial budget. -/
theorem exterior_polar_budget_step (Q : Polynomial ℂ) (m : ℕ)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hS : ∀ j, 0 < j → ‖(exteriorPolar Q).coeff j‖ ≤
      ((m+j).choose j : ℝ)*‖(exteriorPolar Q).coeff 0‖)
    (j : ℕ) (hj : 0 < j) :
    ‖Q.coeff j‖ ≤ ((m+1+j).choose j : ℝ)*‖Q.coeff 0‖ := by
  by_cases hd : Q.natDegree ≤ m+1+j
  · exact (exterior_polynomial_coeff Q hE j).trans
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose j hd) (norm_nonneg _))
  have hjd : j < Q.natDegree := by omega
  have hd0 : 0 < Q.natDegree := by omega
  have hh := hS j hj
  rw [exterior_polar_coeff Q j hjd,exterior_polar_coeff Q 0 hd0] at hh
  simp only [norm_mul,Complex.norm_natCast,Nat.sub_zero] at hh
  have hc := polar_choose_comparison Q.natDegree (m+j) j (by omega) (by omega)
  rw [show m+j+1 = m+1+j by omega] at hc
  have hmul := mul_le_mul_of_nonneg_right hc (norm_nonneg (Q.coeff 0))
  have hpos : 0 < ((Q.natDegree-j : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q.natDegree-j by omega)
  by_contra h
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge h) hpos
  nlinarith only [hh,hmul,hlt]

/-- The actual degree of the final polar, plus the number of polar steps,
    controls every positive coefficient, independently of the original degree. -/
theorem exterior_iterated_polar_budget (Q : Polynomial ℂ) (r m : ℕ)
    (hE : ∀ a ∈ Q.roots, 1 ≤ ‖a‖)
    (hd : (exteriorPolarIter r Q).natDegree ≤ m+1)
    (j : ℕ) (hj : 0 < j) :
    ‖Q.coeff j‖ ≤ ((m+r+j).choose j : ℝ)*‖Q.coeff 0‖ := by
  induction r generalizing Q j with
  | zero =>
    change Q.natDegree ≤ m+1 at hd
    exact (exterior_polynomial_coeff Q hE j).trans
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose j (show Q.natDegree ≤ m+0+j by omega))
        (norm_nonneg _))
  | succ r ih =>
    by_cases hdeg : 0 < Q.natDegree
    · have hES := exterior_polar_roots Q hdeg hE
      change (exteriorPolarIter r (exteriorPolar Q)).natDegree ≤ m+1 at hd
      have hS : ∀ k, 0 < k → ‖(exteriorPolar Q).coeff k‖ ≤
          ((m+r+k).choose k : ℝ)*‖(exteriorPolar Q).coeff 0‖ := by
        intro k hk
        exact ih (Q := exteriorPolar Q) (j := k) hES hd hk
      have h := exterior_polar_budget_step Q (m+r) hE hS j hj
      rw [show m+(r+1)+j = m+r+1+j by omega]
      exact h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j),norm_zero]
      positivity

/-- Saturated origin, arbitrary total degree, with a budget on the degree
    remaining after any number of exterior polar transformations. -/
theorem saturated_origin_iterated_polar_goodman (P Q : Polynomial ℂ) (p r m : ℕ)
    (hp : 0 < p) (hv : AtMostValent p P.eval) (hf : P = X^p*Q)
    (hd : (exteriorPolarIter r Q).natDegree ≤ m+1) (hb : m+r ≤ 2*p-1)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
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
  have hchoose : ((m+r+j).choose j : ℝ) ≤ ((n+p-1).choose j : ℝ) := by
    exact_mod_cast Nat.choose_le_choose j (show m+r+j ≤ n+p-1 by dsimp [j]; omega)
  exact (exterior_iterated_polar_budget Q r m hE hd j hj).trans
    (mul_le_mul_of_nonneg_right hchoose (norm_nonneg _))

end Goodman
end
end
