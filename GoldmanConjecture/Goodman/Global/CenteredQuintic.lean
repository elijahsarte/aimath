module

public import Goodman.Global.QuinticRegion
public import Goodman.Global.PolynomialCriterion

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Affine recentering and subtracting an arbitrary constant preserve
    the valence bound when the new disk lies in the original disk. -/
theorem affine_valence {p : ℕ} {f : ℂ → ℂ} (hv : AtMostValent p f)
    (c w : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖+r ≤ 1) :
    AtMostValent p (fun z => f (c+(r : ℂ)*z)-w) := by
  intro y a ha he hi
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply hv (y+w) (fun i => c+(r : ℂ)*a i)
  · intro i
    change ‖c+(r : ℂ)*a i‖ < 1
    have h := norm_add_le c ((r : ℂ)*a i)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h
    have hai : ‖a i‖ < 1 := ha i
    have hm := mul_lt_mul_of_pos_left hai hr
    linarith only [h, hm, hc]
  · intro i
    have h : f (c+(r : ℂ)*a i)-w = y := he i
    exact sub_eq_iff_eq_add.mp h
  · intro i j hij
    exact hi (mul_left_cancel₀ hr0 (add_left_cancel hij))

/-- The actual shifted coefficients of a degree-five polynomial. -/
def quinticShift (P : Polynomial ℂ) (c : ℂ) (r : ℝ) (j : ℕ) : ℂ :=
  match j with
  | 1 => (P.coeff 1+2*P.coeff 2*c+3*P.coeff 3*c^2+4*P.coeff 4*c^3+5*P.coeff 5*c^4)*(r : ℂ)
  | 2 => (P.coeff 2+3*P.coeff 3*c+6*P.coeff 4*c^2+10*P.coeff 5*c^3)*(r : ℂ)^2
  | 3 => (P.coeff 3+4*P.coeff 4*c+10*P.coeff 5*c^2)*(r : ℂ)^3
  | 4 => (P.coeff 4+5*P.coeff 5*c)*(r : ℂ)^4
  | 5 => P.coeff 5*(r : ℂ)^5
  | _ => 0

/-- Exact binomial translation, including all mixed powers. -/
theorem quinticShift_eval (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (c : ℂ) (r : ℝ) (z : ℂ) :
    (∑ j ∈ Finset.range 6, quinticShift P c r j*z^j) =
      P.eval (c+(r : ℂ)*z)-P.eval c := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, quinticShift]
  ring

/-- Recentered polynomial: coefficient array is exact and degree is retained. -/
theorem quinticShift_polynomial (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (c : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ Q : Polynomial ℂ, Q.natDegree = 5 ∧ Q.coeff = quinticShift P c r ∧
      ∀ z, Q.eval z = P.eval (c+(r : ℂ)*z)-P.eval c := by
  let b := quinticShift P c r
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range 6, monomial j (b j)
  have htail : ∀ j, 5 < j → b j = 0 := by
    intro j hj
    obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k+6 := ⟨j-6, by omega⟩
    subst j
    rfl
  have hb : Q.coeff = b := finite_array_polynomial_coeff b 5 htail
  have h5 : P.coeff 5 ≠ 0 := by
    have hP : P ≠ 0 := by
      intro he
      simp [he] at hd
    have hh : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    change P.coeff P.natDegree ≠ 0 at hh
    rwa [hd] at hh
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hQ5 : Q.coeff 5 ≠ 0 := by
    rw [hb]
    change P.coeff 5*(r : ℂ)^5 ≠ 0
    exact mul_ne_zero h5 (pow_ne_zero _ hr0)
  have hdeg : Q.natDegree = 5 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ hQ5
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le (b j)).trans (by have h := Finset.mem_range.mp hj; omega)
  refine ⟨Q,hdeg,hb,?_⟩
  intro z
  change (∑ j ∈ Finset.range 6, monomial j (b j) : Polynomial ℂ).eval z = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  exact quinticShift_eval P hd c r z

/-- Three-root bounds hold simultaneously at every center and admissible
    radius, not just for the original Taylor coefficients at the origin. -/
theorem bivalent_quintic_all_centers (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (hv : AtMostValent 2 P.eval) (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖+r ≤ 1) :
    ‖quinticShift P c r 3‖ ≤ 6*‖quinticShift P c r 1‖+3*‖quinticShift P c r 2‖ ∧
    ‖quinticShift P c r 4‖ ≤ 8*‖quinticShift P c r 1‖+3*‖quinticShift P c r 2‖ ∧
    ‖quinticShift P c r 5‖ ≤ 3*‖quinticShift P c r 1‖+‖quinticShift P c r 2‖ := by
  obtain ⟨Q,hQd,hQb,hQe⟩ := quinticShift_polynomial P hd c r hr
  have hQ0 : Q.coeff 0 = 0 := by rw [hQb]; rfl
  have hQv : AtMostValent 2 Q.eval := by
    have he : Q.eval = (fun z => P.eval (c+(r : ℂ)*z)-P.eval c) := funext hQe
    rw [he]
    exact affine_valence hv c (P.eval c) r hr hc
  have h := bivalent_quintic_three_exterior Q hQd hQ0 hQv
  rw [hQb] at h
  exact h

/-- At a critical center the first local coefficient vanishes.
    These constraints must hold at every such center. -/
theorem bivalent_quintic_critical_center (P : Polynomial ℂ) (hd : P.natDegree = 5)
    (hv : AtMostValent 2 P.eval) (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖+r ≤ 1)
    (hcrit : P.coeff 1+2*P.coeff 2*c+3*P.coeff 3*c^2+4*P.coeff 4*c^3+5*P.coeff 5*c^4 = 0) :
    ‖quinticShift P c r 3‖ ≤ 3*‖quinticShift P c r 2‖ ∧
    ‖quinticShift P c r 4‖ ≤ 3*‖quinticShift P c r 2‖ ∧
    ‖quinticShift P c r 5‖ ≤ ‖quinticShift P c r 2‖ := by
  have h := bivalent_quintic_all_centers P hd hv c r hr hc
  have h1 : quinticShift P c r 1 = 0 := by
    change (P.coeff 1+2*P.coeff 2*c+3*P.coeff 3*c^2+4*P.coeff 4*c^3+5*P.coeff 5*c^4)*(r : ℂ) = 0
    rw [hcrit, zero_mul]
  rw [h1, norm_zero] at h
  obtain ⟨h3,h4,h5⟩ := h
  exact ⟨by linarith only [h3], by linarith only [h4], by linarith only [h5]⟩

end Goodman
end
end
