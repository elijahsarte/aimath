module

public import Goodman.Global.RotationalFibers

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The product keeps multiplicities: repeated exterior roots are permitted. -/
def exteriorRootProduct (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map (fun a => X-C a)).prod

/-- Pascal induction bounds every coefficient of a product of exterior
    linear factors relative to its constant term. -/
theorem exterior_root_product_coeff (s : Multiset ℂ) :
    (∀ a ∈ s, 1 ≤ ‖a‖) → ∀ j : ℕ,
      ‖(exteriorRootProduct s).coeff j‖ ≤
        (s.card.choose j : ℝ) * ‖(exteriorRootProduct s).coeff 0‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ j
    cases j with
    | zero => simp [exteriorRootProduct]
    | succ j =>
      rw [show exteriorRootProduct (0 : Multiset ℂ) = 1 by simp [exteriorRootProduct]]
      have hz : (1 : Polynomial ℂ).coeff (j+1) = 0 := by
        simp [Polynomial.coeff_one]
      rw [hz, norm_zero]
      positivity
  | cons a s ih =>
    intro hs j
    have ha : 1 ≤ ‖a‖ := hs a (by simp)
    have hs' : ∀ b ∈ s, 1 ≤ ‖b‖ := fun b hb => hs b (by simp [hb])
    let P := exteriorRootProduct s
    have hstep : exteriorRootProduct (a ::ₘ s) = P * (X-C a) := by
      simp [exteriorRootProduct, P, mul_comm]
    have hzero : ‖(exteriorRootProduct (a ::ₘ s)).coeff 0‖ = ‖P.coeff 0‖ * ‖a‖ := by
      rw [hstep, mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, norm_neg, norm_mul]
    cases j with
    | zero => simp
    | succ j =>
      have hj : ‖P.coeff j‖ ≤ (s.card.choose j : ℝ) * ‖P.coeff 0‖ := ih hs' j
      have hj1 : ‖P.coeff (j+1)‖ ≤ (s.card.choose (j+1) : ℝ) * ‖P.coeff 0‖ := ih hs' (j+1)
      have hscale : (s.card.choose j : ℝ) * ‖P.coeff 0‖ ≤
          ((s.card.choose j : ℝ) * ‖P.coeff 0‖) * ‖a‖ := by
        have he := mul_le_mul_of_nonneg_left ha
          (show 0 ≤ (s.card.choose j : ℝ) * ‖P.coeff 0‖ by positivity)
        simpa only [mul_one] using he
      calc
        ‖(exteriorRootProduct (a ::ₘ s)).coeff (j+1)‖ =
            ‖P.coeff j - P.coeff (j+1)*a‖ := by
          rw [hstep, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
        _ ≤ ‖P.coeff j‖ + ‖P.coeff (j+1)‖ * ‖a‖ := by
          simpa only [norm_mul] using norm_sub_le (P.coeff j) (P.coeff (j+1)*a)
        _ ≤ ((s.card.choose j : ℝ) * ‖P.coeff 0‖) * ‖a‖ +
            ((s.card.choose (j+1) : ℝ) * ‖P.coeff 0‖) * ‖a‖ :=
          add_le_add (hj.trans hscale) (mul_le_mul_of_nonneg_right hj1 (norm_nonneg a))
        _ = _ := by
          rw [Multiset.card_cons, Nat.choose_succ_succ, Nat.cast_add, hzero]
          ring

/-- Every coefficient of a polynomial with all its roots exterior obeys
    the binomial envelope. Algebraic closure supplies all multiplicities. -/
theorem exterior_polynomial_coeff (B : Polynomial ℂ)
    (hroot : ∀ a ∈ B.roots, 1 ≤ ‖a‖) (j : ℕ) :
    ‖B.coeff j‖ ≤ (B.natDegree.choose j : ℝ) * ‖B.coeff 0‖ := by
  have hc : B.roots.card = B.natDegree := by rw [IsAlgClosed.card_roots_eq_natDegree]
  have hf : C B.leadingCoeff * exteriorRootProduct B.roots = B :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  have hh := exterior_root_product_coeff B.roots hroot j
  rw [hc] at hh
  have hj : B.coeff j = B.leadingCoeff * (exteriorRootProduct B.roots).coeff j := by
    have he := congrArg (fun Q : Polynomial ℂ => Q.coeff j) hf
    simpa only [coeff_C_mul] using he.symm
  have h0 : B.coeff 0 = B.leadingCoeff * (exteriorRootProduct B.roots).coeff 0 := by
    have he := congrArg (fun Q : Polynomial ℂ => Q.coeff 0) hf
    simpa only [coeff_C_mul] using he.symm
  rw [hj, h0, norm_mul, norm_mul]
  calc
    ‖B.leadingCoeff‖ * ‖(exteriorRootProduct B.roots).coeff j‖ ≤
        ‖B.leadingCoeff‖ * ((B.natDegree.choose j : ℝ) * ‖(exteriorRootProduct B.roots).coeff 0‖) :=
      mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = _ := by ring

/-- A nonzero constant term and the rotational fiber obstruction force
    every root (with multiplicity) of the residue polynomial outside the disk. -/
theorem rotational_polynomial_roots_exterior {p m k : ℕ} (hpm : p < m)
    (A : ℂ → ℂ) (B : Polynomial ℂ) (h0 : B.eval 0 ≠ 0)
    (hv : AtMostValent p (fun z => A (z^m) + z^k * B.eval (z^m))) :
    ∀ a ∈ B.roots, 1 ≤ ‖a‖ := by
  intro a ha
  have hz : B.eval a = 0 := Polynomial.isRoot_of_mem_roots ha
  have ha0 : a ≠ 0 := by
    intro he
    rw [he] at hz
    exact h0 hz
  apply le_of_not_gt
  intro ha1
  exact rotational_residue_nonzero (k := k) hpm A B.eval hv ha0 ha1 hz

/-- All coefficients of the arbitrary-degree nonzero-intercept residue B
    obey a binomial bound, independently of the zero-residue function A. -/
theorem rotational_polynomial_coeff {p m k : ℕ} (hpm : p < m)
    (A : ℂ → ℂ) (B : Polynomial ℂ) (h0 : B.eval 0 ≠ 0)
    (hv : AtMostValent p (fun z => A (z^m) + z^k * B.eval (z^m))) (j : ℕ) :
    ‖B.coeff j‖ ≤ (B.natDegree.choose j : ℝ) * ‖B.coeff 0‖ :=
  exterior_polynomial_coeff B (rotational_polynomial_roots_exterior hpm A B h0 hv) j

end Goodman
end
end
