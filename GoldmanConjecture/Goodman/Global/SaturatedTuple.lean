module

public import Goodman.Global.SaturatedFiber

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Saturation by arbitrary p interior nodes, not necessarily distinct
    or coincident at one center, forces the entire residual fiber exterior. -/
theorem saturated_tuple_quotient_exterior (P Q : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (w : ℂ) (a : Fin p → ℂ)
    (ha : ∀ i, a i ∈ disk)
    (hf : P-C w = (∏ i, (X-C (a i) : Polynomial ℂ))*Q) :
    ∀ b ∈ Q.roots, 1 ≤ ‖b‖ := by
  intro b hb
  apply le_of_not_gt
  intro hlt
  obtain ⟨R,hR⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hb)
  let nodes : Fin (p+1) → ℂ := Fin.cases b a
  have hn : ∀ i, nodes i ∈ disk := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hlt
    · exact ha j
  have hprod : (∏ i, (X-C (nodes i) : Polynomial ℂ)) = (X-C b)*(∏ i, (X-C (a i) : Polynomial ℂ)) := by
    exact Fin.prod_univ_succ (fun i : Fin (p+1) => (X-C (nodes i) : Polynomial ℂ))
  apply polynomial_no_repeated_factor P p hv w nodes hn R
  rw [hprod,hf,hR]
  ring

/-- Degree-general coefficient constraints on any saturated interior fiber.
    This applies to arbitrary valence and all fiber values. -/
theorem saturated_tuple_quotient_coeff (P Q : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (w : ℂ) (a : Fin p → ℂ)
    (ha : ∀ i, a i ∈ disk)
    (hf : P-C w = (∏ i, (X-C (a i) : Polynomial ℂ))*Q) (j : ℕ) :
    ‖Q.coeff j‖ ≤ (Q.natDegree.choose j : ℝ)*‖Q.coeff 0‖ :=
  exterior_polynomial_coeff Q (saturated_tuple_quotient_exterior P Q p hv w a ha hf) j

end Goodman
end
end
