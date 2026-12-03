module

public import Goodman.Global.PolynomialCriterion

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Every polynomial evaluation is analytic on the entire plane. -/
theorem polynomial_eval_analytic_on (P : Polynomial ℂ) (U : Set ℂ) :
    AnalyticOnNhd ℂ P.eval U := by
  have he : P.eval = taylorPartial P.coeff (P.natDegree+1) := by
    funext z
    exact Polynomial.eval_eq_sum_range z
  rw [he]
  exact taylorPartial_analytic P.coeff (P.natDegree+1) U

/-- Repeated nodes in a polynomial factor certificate count toward valence.
    Radial dilation puts any finite interior tuple into a compact unit disk,
    with a strictly larger analytic/valence disk around it. -/
theorem polynomial_no_repeated_factor (P : Polynomial ℂ) (p : ℕ)
    (hv : AtMostValent p P.eval) (w : ℂ) (a : Fin (p+1) → ℂ)
    (ha : ∀ i, a i ∈ disk) (Q : Polynomial ℂ)
    (hfac : P-C w = (∏ i, (X-C (a i) : Polynomial ℂ))*Q) : False := by
  classical
  have ha' : ∀ i, ‖a i‖ < 1 := fun i => ha i
  obtain ⟨δ, hδ, hδle⟩ := finite_positive_radius (Finset.univ : Finset (Fin (p+1)))
    (fun i => 1-‖a i‖) (fun i _ => sub_pos.mpr (ha' i))
  have hδ1 : δ ≤ 1 := by
    have hh := hδle 0 (Finset.mem_univ 0)
    linarith only [hh, norm_nonneg (a 0)]
  let r : ℝ := 1-δ/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrad : ∀ i, ‖a i‖ ≤ r := by
    intro i
    have hh := hδle i (Finset.mem_univ i)
    dsimp [r]
    linarith
  let t : ℝ := 1/r
  have ht : 1 < t := (lt_div_iff₀ hr).2 (by simpa only [one_mul] using hr1)
  have hcap : r*t = 1 := by dsimp [t]; rw [one_div, mul_inv_cancel₀ hr.ne']
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let c : Fin (p+1) → ℂ := fun i => a i / (r : ℂ)
  have hc : ∀ i, ‖c i‖ ≤ 1 := by
    intro i
    dsimp [c]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_iff₀ hr).2 (by simpa only [one_mul] using hrad i)
  have hcont : ContinuousOn Q.eval (Metric.closedBall (0 : ℂ) 1) := by
    intro z _
    exact (polynomial_eval_analytic_on Q Set.univ z (Set.mem_univ z)).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  apply collision_certificate_impossible p (fun z => P.eval ((r : ℂ)*z)) w c ht
    (le_max_left 0 A) hc (radial_analytic (polynomial_eval_analytic_on P disk) hr hcap.le)
    (radial_valence hv hr hcap.le)
  intro z hz
  have hz' : ‖(r : ℂ)*z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hz.le hr.le).trans hcap.le
  have hQ := hA ((r : ℂ)*z) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz')
  have hQ' : ‖Q.eval ((r : ℂ)*z)‖ ≤ max 0 A := hQ.trans (le_max_right 0 A)
  have he := congrArg (Polynomial.eval ((r : ℂ)*z)) hfac
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, eval_linear_factors] at he
  have hscale : ∀ i, ‖(r : ℂ)*z-a i‖ ≤ ‖z-c i‖ := by
    intro i
    have hh : (r : ℂ)*z-a i = (r : ℂ)*(z-c i) := by
      dsimp only [c]
      rw [mul_sub, mul_comm (r : ℂ) (a i / (r : ℂ)), div_mul_cancel₀ _ hrne]
    rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1.le (norm_nonneg (z-c i))
  have hp : (∏ i, ‖(r : ℂ)*z-a i‖) ≤ ∏ i, ‖z-c i‖ :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hscale i)
  change ‖P.eval ((r : ℂ)*z)-w‖ ≤ max 0 A * ∏ i, ‖z-c i‖
  rw [he, norm_mul, norm_prod, mul_comm]
  exact mul_le_mul hQ' hp (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (le_max_left 0 A)

/-- Exact all-fiber criterion with no injectivity premise at all. -/
theorem polynomial_valence_iff_no_repeated_factor (P : Polynomial ℂ) (p : ℕ) :
    AtMostValent p P.eval ↔
      ∀ (w : ℂ) (a : Fin (p+1) → ℂ), (∀ i, a i ∈ disk) →
        ¬ ∃ Q : Polynomial ℂ, P-C w = (∏ i, (X-C (a i) : Polynomial ℂ))*Q := by
  constructor
  · intro hv w a ha hfac
    obtain ⟨Q, hQ⟩ := hfac
    exact polynomial_no_repeated_factor P p hv w a ha Q hQ
  · intro H
    apply (polynomial_valence_iff_no_factor P p).2
    intro w a ha _
    exact H w a ha

/-- A double interior root and another interior root of the same fiber
    are impossible for a bivalent polynomial, even when the points coincide. -/
theorem bivalent_no_double_and_root (P : Polynomial ℂ) (hv : AtMostValent 2 P.eval)
    (w a b : ℂ) (ha : a ∈ disk) (hb : b ∈ disk) (Q : Polynomial ℂ)
    (hfac : P-C w = (X-C a)^2*(X-C b)*Q) : False := by
  refine polynomial_no_repeated_factor P 2 hv w ![a,a,b] ?_ Q ?_
  · intro i
    fin_cases i
    · exact ha
    · exact ha
    · exact hb
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
    change P-C w = ((X-C a)*((X-C a)*((X-C b)*1)))*Q
    rw [hfac]
    ring

end Goodman
end
end
