module

public import Goodman.Global.RegularFiber

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman
open Polynomial

/-- A finite set cannot cover any punctured disk. The radius is shrunk
    in the induction, avoiding all previously forbidden values. -/
theorem exists_small_avoiding (s : Finset ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < ε ∧ w ∉ s := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_, by simp⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
  | @insert a s _ha ih =>
    by_cases hz : a = 0
    · obtain ⟨w, hw0, hw, hnot⟩ := ih ε hε
      refine ⟨w, hw0, hw, ?_⟩
      intro hm
      rcases Finset.mem_insert.mp hm with he | he
      · rw [he, hz, norm_zero] at hw0
        exact (lt_irrefl 0) hw0
      · exact hnot he
    · obtain ⟨w, hw0, hw, hnot⟩ := ih (min ε ‖a‖) (lt_min hε (norm_pos_iff.mpr hz))
      refine ⟨w, hw0, lt_of_lt_of_le hw (min_le_left _ _), ?_⟩
      intro hm
      rcases Finset.mem_insert.mp hm with he | he
      · have hlt := lt_of_lt_of_le hw (min_le_right ε ‖a‖)
        rw [he] at hlt
        exact (lt_irrefl _) hlt
      · exact hnot he

/-- Avoid the finite image of the derivative roots. No common root of the
    shifted polynomial and its derivative means the fiber is separable. -/
theorem small_separable_fiber (P : Polynomial ℂ) (hder : P.derivative ≠ 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ w : ℂ, ‖w‖ < ε ∧ (P - C w).Separable := by
  classical
  let s := P.derivative.roots.toFinset.image P.eval
  obtain ⟨w, _, hw, hnot⟩ := exists_small_avoiding s ε hε
  refine ⟨w, hw, ?_⟩
  change IsCoprime (P - C w) (derivative (P - C w))
  rw [derivative_sub, derivative_C, sub_zero]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro z
  by_cases hz : P.derivative.eval z = 0
  · left
    intro he
    have heval : P.eval z = w := by
      have hh : (P - C w).eval z = 0 := by simpa using he
      simpa only [eval_sub, eval_C, sub_eq_zero] using hh
    apply hnot
    apply Finset.mem_image.mpr
    refine ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hder).2 hz), heval⟩
  · right
    simpa using hz

/-- The fundamental theorem of algebra gives exactly degree-many distinct
    preimages for a separable fiber. -/
theorem enumerate_separable_fiber (P : Polynomial ℂ) (w : ℂ) (n : ℕ)
    (hd : P.natDegree = n) (hs : (P - C w).Separable) :
    ∃ r : Fin n → ℂ, Function.Injective r ∧ ∀ i, P.eval (r i) = w := by
  classical
  let Q := P - C w
  let S := Q.roots.toFinset
  have hcard : S.card = n := by
    change Q.roots.toFinset.card = n
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      IsAlgClosed.card_roots_eq_natDegree]
    change (P - C w).natDegree = n
    rw [Polynomial.natDegree_sub_C, hd]
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
  let r : Fin n → ℂ := fun i => (e.symm i).val
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  · intro i
    have hm : r i ∈ Q.roots := Multiset.mem_toFinset.mp (e.symm i).property
    have he : Q.eval (r i) = 0 := Polynomial.isRoot_of_mem_roots hm
    change (P - C w).eval (r i) = 0 at he
    simpa only [eval_sub, eval_C, sub_eq_zero] using he

/-- Arbitrarily small regular fibers for nonconstant complex polynomials. -/
theorem polynomial_regular_fibers (P : Polynomial ℂ) (hder : P.derivative ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : ℂ) (r : Fin P.natDegree → ℂ), ‖w‖ < ε ∧ Function.Injective r ∧
      ∀ i, P.eval (r i) = w := by
  obtain ⟨w, hw, hs⟩ := small_separable_fiber P hder ε hε
  obtain ⟨r, hr, he⟩ := enumerate_separable_fiber P w P.natDegree rfl hs
  exact ⟨w, r, hw, hr, he⟩

/-- Complete the previous reduction for a polynomial represented by its
    coefficients, once its degree and evaluation are identified. -/
theorem polynomial_bound_of_degree (p : ℕ) (a : ℕ → ℂ) (P : Polynomial ℂ)
    (hd : P.natDegree = p+1)
    (he : ∀ z, P.eval z = (∑ j ∈ Finset.range (p+1), a j*z^j) + a (p+1)*z^(p+1))
    (hv : AtMostValent p P.eval) :
    ‖a (p+1)‖ ≤ ∑ j ∈ Finset.range (p+1), ‖a j‖ := by
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  apply polynomial_bound_of_regular_fibers p a
  · have hf : P.eval = (fun z => (∑ j ∈ Finset.range (p+1), a j*z^j) + a (p+1)*z^(p+1)) := funext he
    rw [← hf]
    exact hv
  · intro ε hε
    obtain ⟨w, hw, hs⟩ := small_separable_fiber P hder ε hε
    obtain ⟨r, hr, hf⟩ := enumerate_separable_fiber P w (p+1) hd hs
    exact ⟨w, r, hw, hr, fun i => (he (r i)).symm.trans (hf i)⟩

/-- Finite coefficient polynomial, with the leading term separated. -/
def coefficientPolynomial (p : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  (∑ j ∈ Finset.range (p+1), monomial j (a j)) + monomial (p+1) (a (p+1))

theorem coefficientPolynomial_eval (p : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    (coefficientPolynomial p a).eval z =
      (∑ j ∈ Finset.range (p+1), a j*z^j) + a (p+1)*z^(p+1) := by
  unfold coefficientPolynomial
  rw [Polynomial.eval_add]
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

theorem coefficientPolynomial_degree (p : ℕ) (a : ℕ → ℂ) (ha : a (p+1) ≠ 0) :
    (coefficientPolynomial p a).natDegree = p+1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold coefficientPolynomial
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro j hj
      exact (Polynomial.natDegree_monomial_le (a j)).trans (Nat.le_of_lt (Finset.mem_range.mp hj))
    · exact Polynomial.natDegree_monomial_le _
  · unfold coefficientPolynomial
    rw [Polynomial.coeff_add]
    rw [Polynomial.finsetSum_coeff]
    have hzero : (∑ j ∈ Finset.range (p+1), (monomial j (a j)).coeff (p+1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j ≠ p+1 := ne_of_lt (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne' hne
    rw [hzero, zero_add, Polynomial.coeff_monomial, Finsupp.single_eq_same]
    exact ha

/-- Unconditional (relative to at-most-p valence) leading-coefficient bound
    for polynomials of degree at most p+1, including repeated zero fibers. -/
theorem polynomial_leading_bound (p : ℕ) (a : ℕ → ℂ)
    (hv : AtMostValent p (fun z => (∑ j ∈ Finset.range (p+1), a j*z^j) +
      a (p+1)*z^(p+1))) :
    ‖a (p+1)‖ ≤ ∑ j ∈ Finset.range (p+1), ‖a j‖ := by
  by_cases ha : a (p+1) = 0
  · rw [ha, norm_zero]
    exact Finset.sum_nonneg (fun j _ => norm_nonneg (a j))
  · apply polynomial_bound_of_degree p a (coefficientPolynomial p a)
      (coefficientPolynomial_degree p a ha) (coefficientPolynomial_eval p a)
    have hf : (coefficientPolynomial p a).eval = (fun z => (∑ j ∈ Finset.range (p+1), a j*z^j) + a (p+1)*z^(p+1)) :=
      funext (coefficientPolynomial_eval p a)
    rw [hf]
    exact hv

end Goodman
end
end
