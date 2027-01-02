module

public import Goodman.Global.FiveNearDegree
public import Goodman.Global.SaturatedFiber
public import Goodman.Global.CenteredQuintic

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Recenter and rescale a polynomial on any disk contained in the unit disk. -/
def centeredPolynomial (P : Polynomial ℂ) (c : ℂ) (r : ℝ) : Polynomial ℂ :=
  P.comp (C c+C (r : ℂ)*X)-C (P.eval c)

theorem centeredPolynomial_eval (P : Polynomial ℂ) (c : ℂ) (r : ℝ) (z : ℂ) :
    (centeredPolynomial P c r).eval z = P.eval (c+(r : ℂ)*z)-P.eval c := by
  simp [centeredPolynomial,eval_comp]

theorem centeredPolynomial_degree_le (P : Polynomial ℂ) (c : ℂ) (r : ℝ) :
    (centeredPolynomial P c r).natDegree ≤ P.natDegree := by
  have ha : (C c+C (r : ℂ)*X : Polynomial ℂ).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · have hh : (C (r : ℂ)*X : Polynomial ℂ).natDegree ≤ (C (r : ℂ) : Polynomial ℂ).natDegree+(X : Polynomial ℂ).natDegree := natDegree_mul_le
      simpa using hh
  unfold centeredPolynomial
  rw [sub_eq_add_neg]
  apply natDegree_add_le_of_degree_le
  · calc
      _ ≤ P.natDegree*(C c+C (r : ℂ)*X : Polynomial ℂ).natDegree := natDegree_comp_le
      _ ≤ P.natDegree*1 := Nat.mul_le_mul_left _ ha
      _ = _ := Nat.mul_one _
  · simp

theorem centeredPolynomial_valence (P : Polynomial ℂ) (p : ℕ) (hv : AtMostValent p P.eval)
    (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖+r ≤ 1) :
    AtMostValent p (centeredPolynomial P c r).eval := by
  have he : (centeredPolynomial P c r).eval = fun z => P.eval (c+(r : ℂ)*z)-P.eval c :=
    funext (centeredPolynomial_eval P c r)
  rw [he]
  exact affine_valence hv c (P.eval c) r hr hc

theorem centeredPolynomial_coeff_zero (P : Polynomial ℂ) (c : ℂ) (r : ℝ) :
    (centeredPolynomial P c r).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,centeredPolynomial_eval]
  simp

theorem centeredPolynomial_coeff_one (P : Polynomial ℂ) (c : ℂ) (r : ℝ) :
    (centeredPolynomial P c r).coeff 1 = (r : ℂ)*P.derivative.eval c := by
  have he : ((centeredPolynomial P c r).derivative).coeff 0 = (centeredPolynomial P c r).coeff 1 := by
    simp [coeff_derivative]
  rw [← he,coeff_zero_eq_eval_zero]
  simp [centeredPolynomial,derivative_comp,eval_comp,derivative_mul]

/-- Every admissible center satisfies the degree-p+5 rows, not just the origin. -/
theorem centered_degree_five_goodman (P : Polynomial ℂ) (p : ℕ) (hp : 6 ≤ p)
    (hd : P.natDegree ≤ p+5) (hv : AtMostValent p P.eval) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hc : ‖c‖+r ≤ 1) (n : ℕ) (hn : p < n) :
    ‖(centeredPolynomial P c r).coeff n‖ ≤ bound p n (centeredPolynomial P c r).coeff := by
  exact polynomial_degree_le_p_add_five_goodman _ p hp ((centeredPolynomial_degree_le P c r).trans hd)
    (centeredPolynomial_coeff_zero P c r) (centeredPolynomial_valence P p hv c r hr hc) n hn

/-- For any saturated center, the ordinary exterior binomial bound uses the
    original degree and holds simultaneously for every admissible radius. -/
theorem centered_saturated_coeff_bound (P : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖+r ≤ 1)
    (hlow : ∀ j < p, (centeredPolynomial P c r).coeff j = 0) (j : ℕ) :
    ‖(centeredPolynomial P c r).coeff (p+j)‖ ≤ ((P.natDegree-p).choose j : ℝ)*‖(centeredPolynomial P c r).coeff p‖ := by
  have hh := saturated_origin_coeff_bound (centeredPolynomial P c r) p (centeredPolynomial_valence P p hv c r hr hc) hlow j
  have hm : ((centeredPolynomial P c r).natDegree-p).choose j ≤ (P.natDegree-p).choose j :=
    Nat.choose_le_choose j (Nat.sub_le_sub_right (centeredPolynomial_degree_le P c r) p)
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (norm_nonneg _))

/-- Necessary local constraints at every critical point of a bivalent sextic. -/
theorem bivalent_sextic_critical_center_rows (P : Polynomial ℂ) (hd : P.natDegree ≤ 6)
    (hv : AtMostValent 2 P.eval) (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖+r ≤ 1)
    (hcrit : P.derivative.eval c = 0) :
    let Q := centeredPolynomial P c r
    ‖Q.coeff 3‖ ≤ 4*‖Q.coeff 2‖ ∧ ‖Q.coeff 4‖ ≤ 6*‖Q.coeff 2‖ ∧
    ‖Q.coeff 5‖ ≤ 4*‖Q.coeff 2‖ ∧ ‖Q.coeff 6‖ ≤ ‖Q.coeff 2‖ := by
  let Q := centeredPolynomial P c r
  have hz : ∀ j < 2, Q.coeff j = 0 := by
    intro j hj
    interval_cases j
    · exact centeredPolynomial_coeff_zero P c r
    · change (centeredPolynomial P c r).coeff 1 = 0
      rw [centeredPolynomial_coeff_one,hcrit,mul_zero]
  have h (j : ℕ) : ‖Q.coeff (2+j)‖ ≤ ((4 : ℕ).choose j : ℝ)*‖Q.coeff 2‖ := by
    have hh := centered_saturated_coeff_bound P 2 hv c r hr hc hz j
    have hm := Nat.choose_le_choose j (show P.natDegree-2 ≤ 4 by omega)
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (norm_nonneg _))
  have h3 := h 1
  have h4 := h 2
  have h5 := h 3
  have h6 := h 4
  norm_num [Nat.choose] at h3 h4 h5 h6
  exact ⟨h3,h4,h5,h6⟩

end Goodman
end
end
