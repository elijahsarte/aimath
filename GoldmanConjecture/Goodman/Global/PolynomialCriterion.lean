module

public import Goodman.Global.PolynomialStability

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The residual problem expressed solely in terms of actual polynomial
    coefficients and their geometric valence. No analytic hypotheses remain. -/
def PolynomialCoefficientConjecture : Prop :=
  ∀ (p n : ℕ) (P : Polynomial ℂ), 0 < p → p < n → P.coeff 0 = 0 →
    AtMostValent p P.eval → ‖P.coeff n‖ ≤ bound p n P.coeff

/-- Evaluation of any complex polynomial has its finite coefficient series. -/
theorem polynomial_coeff_represents (P : Polynomial ℂ) (h0 : P.coeff 0 = 0) :
    Represents P.eval P.coeff := by
  refine ⟨h0, ?_⟩
  intro z _
  change HasSum (fun j => P.coeff j * z ^ j) (P.eval z)
  rw [Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hdeg : P.natDegree < j := by
    have h : ¬ j < P.natDegree+1 := fun h => hj (Finset.mem_range.mpr h)
    omega
  rw [coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

/-- Finite coefficient arrays can be identified exactly with coefficients of
    a polynomial, including the zero tail. -/
theorem finite_array_polynomial_coeff (b : ℕ → ℂ) (N : ℕ)
    (htail : ∀ j, N < j → b j = 0) :
    (∑ i ∈ Finset.range (N+1), monomial i (b i) : Polynomial ℂ).coeff = b := by
  funext j
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ∈ Finset.range (N+1)
  · calc
      _ = (monomial j (b j) : Polynomial ℂ).coeff j := by
        apply Finset.sum_eq_single j
        · intro i _ hi
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne' hi
        · intro h
          exact False.elim (h hj)
      _ = b j := by rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
  · have hzero : ∀ i ∈ Finset.range (N+1), (monomial i (b i) : Polynomial ℂ).coeff j = 0 := by
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne' hne
    rw [Finset.sum_eq_zero hzero, htail j (by
      have h : ¬ j < N+1 := fun h => hj (Finset.mem_range.mpr h)
      omega)]

/-- The sharp conjecture is exactly the algebraic polynomial coefficient
    problem. The R14 theorem supplies the full analytic reduction. -/
theorem polynomial_coefficients_iff_conjecture : PolynomialCoefficientConjecture ↔ Conjecture := by
  constructor
  · intro H
    apply polynomial_series_iff_conjecture.mp
    intro p n f b N hp hn _ha hv hb htail
    let P : Polynomial ℂ := ∑ i ∈ Finset.range (N+1), monomial i (b i)
    have hcoeff : P.coeff = b := finite_array_polynomial_coeff b N htail
    have h0 : P.coeff 0 = 0 := by rw [hcoeff, hb.1]
    have he : ∀ z ∈ disk, P.eval z = f z := by
      intro z hz
      have hs := (polynomial_coeff_represents P h0).2 z hz
      rw [hcoeff] at hs
      exact hs.unique (hb.2 z hz)
    have hvP : AtMostValent p P.eval := by
      intro w a ha hw hi
      exact hv w a ha (fun i => (he (a i) (ha i)).symm.trans (hw i)) hi
    have h := H p n P hp hn h0 hvP
    rw [hcoeff] at h
    exact h
  · intro H p n P hp hn h0 hv
    have he : P.eval = taylorPartial P.coeff (P.natDegree+1) := by
      funext z
      exact Polynomial.eval_eq_sum_range z
    have ha : AnalyticOnNhd ℂ P.eval disk := by
      rw [he]
      exact taylorPartial_analytic P.coeff (P.natDegree+1) disk
    exact H p n P.eval P.coeff hp hn ha hv (polynomial_coeff_represents P h0)

/-- A polynomial is at most p-valent exactly when no polynomial obtained
    by subtracting a constant is divisible by p+1 distinct interior factors.
    This is an all-fiber condition, not a test only at the zero fiber. -/
theorem polynomial_valence_iff_no_factor (P : Polynomial ℂ) (p : ℕ) :
    AtMostValent p P.eval ↔
      ∀ (w : ℂ) (a : Fin (p+1) → ℂ), (∀ i, a i ∈ disk) → Function.Injective a →
        ¬ ∃ Q : Polynomial ℂ, P-C w = (∏ i, (X-C (a i) : Polynomial ℂ))*Q := by
  classical
  constructor
  · intro hv w a ha hi hfac
    obtain ⟨Q, hQ⟩ := hfac
    apply hv w a ha _ hi
    intro i
    have he := congrArg (Polynomial.eval (a i)) hQ
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, eval_linear_factors] at he
    have hz : (∏ j, (a i-a j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact sub_self _
    rw [hz, zero_mul] at he
    exact sub_eq_zero.mp he
  · intro H w a ha he hi
    have hs : ∀ z ∈ Finset.univ.image a, (P-C w).eval z = 0 := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hiw : P.eval (a i) = w := he i
      rw [Polynomial.eval_sub, Polynomial.eval_C, hiw, sub_self]
    obtain ⟨Q, hQ⟩ := factor_distinct_roots (P-C w) (Finset.univ.image a) hs
    have hp : (∏ x ∈ Finset.univ.image a, (X-C x : Polynomial ℂ)) = ∏ i, (X-C (a i) : Polynomial ℂ) := by
      rw [Finset.prod_image (fun i _ j _ hij => hi hij)]
    rw [hp] at hQ
    exact H w a ha hi ⟨Q, hQ⟩

end Goodman
end
end
