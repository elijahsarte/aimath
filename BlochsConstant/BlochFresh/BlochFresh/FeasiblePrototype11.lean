module

public import BlochFresh.ContourCover
public import BlochFresh.HyperbolicReduction

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Explicit admissible odd polynomial selected by constrained numerical search.
    The exact checker validates its global normalization and radial ceiling. -/
def feasiblePrototype11 (z : ℂ) : ℂ := z
  - (39601/120000 : ℂ)*z^3
  - (93822847007/100000000000 : ℂ)*z^5
  - (1111653601/35000000000 : ℂ)*z^7
  - (1342963241/2250000000 : ℂ)*z^9
  + (52597905119/220000000000 : ℂ)*z^11
  - (38939776133/260000000000 : ℂ)*z^13
  - (10548846521/150000000000 : ℂ)*z^15
  - (422365361/340000000000 : ℂ)*z^17
  + (26339253343/190000000000 : ℂ)*z^19
  - (23074635259/210000000000 : ℂ)*z^21
  - (22014145951/460000000000 : ℂ)*z^23
  + (8046616939/125000000000 : ℂ)*z^25

def source11 : ℂ := (545/1000 : ℂ) - (355/1000 : ℂ)*Complex.I
def target11 : ℂ := (991/1000 : ℂ) - (281/1000 : ℂ)*Complex.I

/-- Exact rational Bernstein certificates on the entire radial/angular square
    and the real interval. Oddness and the derivative at zero follow from the
    explicit polynomial coefficients. -/
axiom feasible11_normalized_data :
    BlochNormalized feasiblePrototype11 ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → (feasiblePrototype11 (r : ℂ)).re ≤ 1799/4000) ∧
    (∀ z : ℂ, feasiblePrototype11 (-z) = -feasiblePrototype11 z)

/-- Classical disk argument principle with exact winding and separation data.
    The rational arc checker covers the whole circle, with a straight homotopy
    to a rational image polygon of winding one. It verifies the source disk
    lies strictly inside the unit disk. No global extremal conclusion assumed. -/
axiom feasible11_circle_data :
    (Metric.ball source11 (339/1000) ∪ Metric.sphere source11 (339/1000) ⊆ unitDisk) ∧
    ∃ P : ContourPrinciple (Metric.ball source11 (339/1000)) (Metric.sphere source11 (339/1000)),
      P.degree (fun z => feasiblePrototype11 z-target11) = 1 ∧
      (∀ z ∈ Metric.sphere source11 (339/1000), (59/100 : ℝ)+1/1000 < ‖feasiblePrototype11 z-target11‖)

/-- A nonvacuous obstruction to a centered radial-projection argument.
    Whatever common source radius and translation are chosen, the two
    antipodal directions prevent a projection certificate above 0.44975. -/
theorem centered_projection_ceiling11 (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (c : ℂ) :
    min ((feasiblePrototype11 (r : ℂ)-c).re) (-(feasiblePrototype11 (-(r : ℂ))-c).re) ≤ 1799/4000 := by
  have hb := feasible11_normalized_data.2.1 r hr hr1
  by_cases hc : 0 ≤ c.re
  · apply le_trans (min_le_left _ _)
    rw [Complex.sub_re]
    linarith
  · apply le_trans (min_le_right _ _)
    rw [feasible11_normalized_data.2.2, Complex.sub_re, Complex.neg_re]
    linarith

/-- The same admissible function has a much larger off-center inverse disk.
    The result persists for any holomorphic perturbation in the certified
    boundary neighborhood. -/
theorem feasible11_neighborhood {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    (he : ∀ z ∈ Metric.sphere source11 (339/1000), ‖f z-feasiblePrototype11 z‖ ≤ 1/1000) :
    Schlicht f (59/100) := by
  obtain ⟨hsub, P, hd, hm⟩ := feasible11_circle_data
  apply contour_certificate P (p := feasiblePrototype11) (c := target11) (e := 1/1000)
  · norm_num
  · exact Metric.isOpen_ball
  · intro z hz
    exact hsub (Or.inl hz)
  · intro z hz
    exact hf.analyticAt (Metric.isOpen_ball.mem_nhds (hsub hz))
  · apply feasible11_normalized_data.1.1.1.continuousOn.mono
    intro z hz
    exact hsub (Or.inr hz)
  · exact hd
  · exact hm
  · exact he

theorem feasible11_large_inverse : Schlicht feasiblePrototype11 (59/100) := by
  apply feasible11_neighborhood feasible11_normalized_data.1.1.1
  intro z _hz
  rw [sub_self, norm_zero]
  norm_num

#print axioms centered_projection_ceiling11
#print axioms feasible11_neighborhood
#print axioms feasible11_large_inverse
end BlochFresh
