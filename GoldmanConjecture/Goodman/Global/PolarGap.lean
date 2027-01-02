module

public import Goodman.Global.ExteriorPolar
public import Goodman.Global.SaturatedFiber

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The polar transformation has degree at most one less than the
    original degree for every polynomial, not only exterior ones. -/
theorem exterior_polar_degree_le (Q : Polynomial ℂ) :
    (exteriorPolar Q).natDegree ≤ Q.natDegree-1 := by
  unfold exteriorPolar
  have hr : (Polynomial.reflect Q.natDegree Q).natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_reflect_le.trans (max_self _).le
  have hD := Polynomial.natDegree_derivative_le (Polynomial.reflect Q.natDegree Q)
  have hD' : (Polynomial.reflect Q.natDegree Q).derivative.natDegree ≤ Q.natDegree-1 := by omega
  exact Polynomial.natDegree_reflect_le.trans (max_le (le_refl _) hD')

/-- The largest nonleading nonzero index determines the exact degree of
    the polar transform. This applies to arbitrary gaps in the top jet. -/
theorem exterior_polar_degree_gap (Q : Polynomial ℂ) (m : ℕ)
    (hm : m < Q.natDegree) (hnz : Q.coeff m ≠ 0)
    (hgap : ∀ j, m < j → j < Q.natDegree → Q.coeff j = 0) :
    (exteriorPolar Q).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hjd : j < Q.natDegree
    · rw [exterior_polar_coeff Q j hjd,hgap j hj hjd,mul_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by have h := exterior_polar_degree_le Q; omega)
  · rw [exterior_polar_coeff Q m hm]
    exact mul_ne_zero (by exact_mod_cast (show Q.natDegree-m ≠ 0 by omega)) hnz

/-- A high-coefficient gap yields a closed binomial estimate with the
    actual largest nonleading index in place of the original degree. -/
theorem exterior_gap_weighted_bound (Q : Polynomial ℂ) (m j : ℕ)
    (hm : m < Q.natDegree) (hnz : Q.coeff m ≠ 0)
    (hgap : ∀ k, m < k → k < Q.natDegree → Q.coeff k = 0)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hj : j < Q.natDegree) :
    ((Q.natDegree-j : ℕ) : ℝ)*‖Q.coeff j‖ ≤
      (m.choose j : ℝ)*Q.natDegree*‖Q.coeff 0‖ := by
  have h := exterior_polar_weighted_bound Q hE j hj
  rw [exterior_polar_degree_gap Q m hm hnz hgap] at h
  exact h

/-- Saturation at the origin transfers the gap improvement to the
    original multivalent polynomial, in every degree and valence. -/
theorem saturated_origin_gap_weighted_bound (P Q : Polynomial ℂ) (p m j : ℕ)
    (hv : AtMostValent p P.eval) (hf : P = X^p*Q)
    (hm : m < Q.natDegree) (hnz : Q.coeff m ≠ 0)
    (hgap : ∀ k, m < k → k < Q.natDegree → Q.coeff k = 0)
    (hj : j < Q.natDegree) :
    ((Q.natDegree-j : ℕ) : ℝ)*‖P.coeff (p+j)‖ ≤
      (m.choose j : ℝ)*Q.natDegree*‖P.coeff p‖ := by
  have hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖ := by
    apply saturated_fiber_quotient_exterior P Q p hv 0 0
    · simp [disk]
    · simpa using hf
  have he : P.coeff (p+j) = Q.coeff j := by rw [hf,Nat.add_comm p j,coeff_X_pow_mul]
  have h0 : P.coeff p = Q.coeff 0 := by
    simpa only [add_zero] using (show P.coeff (p+0) = Q.coeff 0 by
      rw [hf,Nat.add_comm p 0,coeff_X_pow_mul])
  rw [he,h0]
  exact exterior_gap_weighted_bound Q m j hm hnz hgap hE hj

end Goodman
end
end
