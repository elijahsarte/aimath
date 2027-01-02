module

public import Goodman.Global.MultiplicityCriterion
public import Goodman.Global.ResidueCoefficients

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A fiber with multiplicity p at one interior point has no further
    interior factor, including a further copy of the same point. -/
theorem saturated_fiber_quotient_exterior (P Q : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (c w : ℂ) (hc : c ∈ disk)
    (hfac : P-C w = (X-C c)^p*Q) : ∀ a ∈ Q.roots, 1 ≤ ‖a‖ := by
  intro a ha
  apply le_of_not_gt
  intro ha1
  have hroot : Q.IsRoot a := Polynomial.isRoot_of_mem_roots ha
  obtain ⟨R,hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let nodes : Fin (p+1) → ℂ := Fin.cases a (fun _ => c)
  have hn : ∀ i, nodes i ∈ disk := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact ha1
    · exact hc
  have hprod : (∏ i, (X-C (nodes i) : Polynomial ℂ)) = (X-C a)*(X-C c)^p := by
    rw [Fin.prod_univ_succ]
    change (X-C a)*(∏ _ : Fin p, (X-C c : Polynomial ℂ)) = _
    simp
  apply polynomial_no_repeated_factor P p hv w nodes hn R
  rw [hprod, hfac, hR]
  ring

/-- At the origin a saturated fiber gives binomial bounds on the
    remaining coefficients directly, without passing to regular values. -/
theorem saturated_origin_quotient_bound (P Q : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (w : ℂ)
    (hfac : P-C w = X^p*Q) (j : ℕ) :
    ‖Q.coeff j‖ ≤ (Q.natDegree.choose j : ℝ)*‖Q.coeff 0‖ := by
  apply exterior_polynomial_coeff Q _ j
  apply saturated_fiber_quotient_exterior P Q p hv 0 w
  · change ‖(0 : ℂ)‖ < 1
    simp
  · simpa using hfac

/-- The initial p-fold zero of a p-valent polynomial forces a binomial
    envelope on its own higher coefficients (not just on the quotient). -/
theorem saturated_origin_coeff_bound (P : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (hlow : ∀ j < p, P.coeff j = 0) (j : ℕ) :
    ‖P.coeff (p+j)‖ ≤ ((P.natDegree-p).choose j : ℝ)*‖P.coeff p‖ := by
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨Q,hQ⟩ := (Polynomial.X_pow_dvd_iff).2 hlow
  have hQ0 : Q ≠ 0 := by
    intro he
    apply hP
    simp [hQ, he]
  have hX : (X^p : Polynomial ℂ) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hd : P.natDegree = p+Q.natDegree := by
    rw [hQ, natDegree_mul hX hQ0, natDegree_X_pow]
  have hfac : P-C 0 = X^p*Q := by simpa using hQ
  have hh := saturated_origin_quotient_bound P Q p hv 0 hfac j
  have hj : P.coeff (p+j) = Q.coeff j := by
    rw [hQ, Nat.add_comm p j, coeff_X_pow_mul]
  have hzero : P.coeff p = Q.coeff 0 := by
    simpa only [add_zero] using (show P.coeff (p+0) = Q.coeff 0 by
      rw [hQ, Nat.add_comm p 0, coeff_X_pow_mul])
  have hdeg : P.natDegree-p = Q.natDegree := by omega
  rw [hj, hzero, hdeg]
  exact hh

end Goodman
end
end
