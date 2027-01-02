module

public import BlochFresh.WeightedUpper
public import BlochFresh.CauchyCertificates

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- All preimages have a small derivative, including the case of no preimages.
    This is a quantitative extension of a completely ramified target value. -/
def SoftBarrier (f : ℂ → ℂ) (w : ℂ) (e : ℝ) : Prop :=
  ∀ z ∈ unitDisk, f z = w → ‖deriv f z‖ ≤ e

/-- A soft barrier cannot be deeper inside a right-inverse disk than its
    derivative tolerance. Cauchy's estimate is applied on a strictly smaller
    ball, so no boundary extension of the inverse is assumed. -/
theorem inverse_soft_barrier_margin {f g : ℂ → ℂ} {c w : ℂ} {r e : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk)
    (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hm : MapsTo g (Metric.ball c r) unitDisk)
    (hi : ∀ y ∈ Metric.ball c r, f (g y) = y)
    (he : 0 ≤ e) (hb : SoftBarrier f w e) : r ≤ dist w c+e := by
  by_contra! h
  have hw : w ∈ Metric.ball c r := Metric.mem_ball.mpr (by linarith)
  obtain ⟨ρ,hρe,hρ⟩ := exists_between (show e < r-dist w c by linarith)
  have hρ0 : 0 < ρ := lt_of_le_of_lt he hρe
  have hsub : Metric.closedBall w ρ ⊆ Metric.ball c r := by
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    exact Metric.mem_ball.mpr (by linarith [dist_triangle y w c])
  have hgc : DiffContOnCl ℂ g (Metric.ball w ρ) := hg.diffContOnCl_ball hsub
  have hgd : ‖deriv g w‖ ≤ 1/ρ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hgc
    (fun y hy => (show ‖g y‖ < 1 by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hm (hsub (Metric.sphere_subset_closedBall hy))).le)
  have hz := hm hw
  have hfd := ((hf (g w) hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hgd' := ((hg w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hcomp := hfd.comp w hgd'
  have heq : (fun y => f (g y)) =ᶠ[𝓝 w] (fun y => y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    exact hi y hy
  have hprod := heq.deriv_eq
  have hid : deriv (fun y : ℂ => y) w = 1 := (hasDerivAt_id w).deriv
  change deriv (f ∘ g) w = deriv (fun y : ℂ => y) w at hprod
  rw [hcomp.deriv, hid] at hprod
  have hnorm := congrArg (fun x : ℂ => ‖x‖) hprod
  simp only [norm_mul, norm_one] at hnorm
  have h1 := mul_le_mul_of_nonneg_right (hb (g w) hz (hi w hw)) (norm_nonneg (deriv g w))
  have h2 := mul_le_mul_of_nonneg_left hgd he
  have h3 : e*(1/ρ) < 1 := by
    calc
      e*(1/ρ) = e/ρ := by ring
      _ < 1 := (div_lt_iff₀ hρ0).mpr (by simpa using hρe)
  linarith

/-- A net of approximate barriers implies a genuine cap with an additive
    tolerance. No claim that an approximate critical point is exactly ramified. -/
theorem soft_barrier_net_cap {f : ℂ → ℂ} {U e : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk) (he : 0 ≤ e)
    (net : ∀ c : ℂ, ∃ w : ℂ, SoftBarrier f w e ∧ dist w c ≤ U) :
    RadiusCap f (U+e) := by
  intro r hr
  obtain ⟨_,c,g,hg,hm,hi⟩ := hr
  obtain ⟨w,hb,hw⟩ := net c
  linarith [inverse_soft_barrier_margin hf hg hm hi he hb]

/-- Quantitative residual of a power differential identity, only at preimages
    of the target barrier. This tolerates a certified analytic residual. -/
theorem soft_barrier_of_power_residual {f : ℂ → ℂ} {w : ℂ} {e : ℝ} {n : ℕ}
    (he : 0 ≤ e) (hn : 0 < n)
    (h : ∀ z ∈ unitDisk, f z = w → ‖(deriv f z)^n‖ ≤ e^n) :
    SoftBarrier f w e := by
  intro z hz hw
  have hh := h z hz hw
  rw [norm_pow] at hh
  by_contra! hbad
  exact (not_lt_of_ge hh) (pow_lt_pow_left₀ hbad he (ne_of_gt hn))

/-- Use an approximate analytic model only for normalization, while preserving
    the independent radius-cap proof for the actual function. -/
theorem upper_from_value_approximation {H P : ℂ → ℂ} {a : ℂ} {R N s t e : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hP : DifferentiableOn ℂ P unitDisk)
    (ha : a ∈ Metric.closedBall (0 : ℂ) s) (hst : s < t) (ht : t < 1)
    (herror : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖P z-H z‖ ≤ e)
    (hcap : RadiusCap H R) (hN : 0 < N)
    (hweight : N ≤ (1-‖a‖^2)*(‖deriv P a‖-e/(t-s))) : UpperWitness (R/N) := by
  have has : ‖a‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using ha
  have ha1 : ‖a‖ < 1 := lt_of_le_of_lt has (lt_trans hst ht)
  have hau : a ∈ unitDisk := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using ha1
  have hp : 0 ≤ 1-‖a‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ 1+‖a‖ by positivity)]
  have herr := cauchy_derivative_error hst ht hH hP herror ha
  have hb := norm_add_le (deriv P a-deriv H a) (deriv H a)
  have heq : deriv P a-deriv H a+deriv H a = deriv P a := by ring
  rw [heq] at hb
  have hder : ‖deriv P a‖-e/(t-s) ≤ ‖deriv H a‖ := by linarith
  exact upper_from_weighted_derivative hau hH hN hcap
    (le_trans hweight (mul_le_mul_of_nonneg_left hder hp))

#print axioms inverse_soft_barrier_margin
#print axioms soft_barrier_net_cap
#print axioms soft_barrier_of_power_residual
#print axioms upper_from_value_approximation
end BlochFresh
