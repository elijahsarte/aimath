module

public import BlochFresh.GreenReference48
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Cartesian squared radius equals the norm squared. -/
theorem reference_sq_norm49 (z : ℂ) : referenceSq48 z = ‖z‖^2 := by
  change Complex.normSq z = ‖z‖^2
  exact (Complex.sq_norm z).symm

/-- Exact polar reduction of the actual annular cutoff, including its support. -/
theorem annular_polar_density49 (δ : ℝ) (hδ : 0 < δ) (p : ℝ × ℝ) :
    polarCoord.target.indicator (fun q : ℝ × ℝ => q.1 •
      unitDisk.indicator (annularReference48 δ) (Complex.polarCoord.symm q)) p =
    (Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q : ℝ × ℝ => q.1⁻¹) p := by
  by_cases hp : p ∈ polarCoord.target
  · have hp' : 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := by
      simpa only [polarCoord_target, mem_prod, mem_Ioi] using hp
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp'.1]
    have hs : referenceSq48 (Complex.polarCoord.symm p) = p.1^2 := by
      rw [reference_sq_norm49, hn]
    have hm : Complex.polarCoord.symm p ∈ unitDisk ↔ p.1 < 1 := by
      simp only [unitDisk, Metric.mem_ball, dist_zero_right, hn]
    rw [indicator_of_mem hp]
    change p.1 • unitDisk.indicator (annularReference48 δ) (Complex.polarCoord.symm p) = _
    by_cases hr : p.1 < 1
    · rw [indicator_of_mem (hm.mpr hr)]
      by_cases hd : δ ≤ p.1
      · have hsq : δ^2 ≤ referenceSq48 (Complex.polarCoord.symm p) := by
          rw [hs]
          nlinarith [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (le_of_lt hp'.1) (le_of_lt hδ))]
        have he : p ∈ Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hd,hr⟩,hp'.2⟩
        rw [indicator_of_mem he, annularReference48, indicator_of_mem (show Complex.polarCoord.symm p ∈ {w : ℂ | δ^2 ≤ referenceSq48 w} from hsq), localizedReference48, max_eq_right hsq, hs, smul_eq_mul]
        rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp'.1), one_mul]
      · have hsq : ¬ δ^2 ≤ referenceSq48 (Complex.polarCoord.symm p) := by
          rw [hs]
          have hlt := lt_of_not_ge hd
          nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hδ hp'.1)]
        have he : p ∉ Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h => hd h.1.1
        rw [indicator_of_notMem he, annularReference48, indicator_of_notMem (show Complex.polarCoord.symm p ∉ {w : ℂ | δ^2 ≤ referenceSq48 w} from hsq), smul_zero]
    · have he : p ∉ Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr h.1.2
      rw [indicator_of_notMem (fun h => hr (hm.mp h)), indicator_of_notMem he, smul_zero]
  · have he : p ∉ Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      intro h
      apply hp
      rw [polarCoord_target]
      exact ⟨lt_of_lt_of_le hδ h.1.1,h.2⟩
    rw [indicator_of_notMem hp, indicator_of_notMem he]

/-- The annular energy is precisely the radial logarithmic mass. -/
theorem annular_reference_mass49 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ z, annularReference48 δ z ∂(volume.restrict unitDisk)) =
      (2*Real.pi)*Real.log (1/δ) := by
  have hD : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hE : MeasurableSet (Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi) := measurableSet_Ico.prod measurableSet_Ioo
  have hpolar := Complex.integral_comp_polarCoord_symm (unitDisk.indicator (annularReference48 δ))
  have hrad : (∫ r : ℝ in Ico δ 1, r⁻¹) = Real.log (1/δ) := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ1]
    exact integral_inv_of_pos hδ (by norm_num)
  have hangle : (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2*Real.pi := by
    rw [setIntegral_one_eq_measureReal, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  calc
    _ = ∫ z, unitDisk.indicator (annularReference48 δ) z := (integral_indicator hD).symm
    _ = ∫ p in polarCoord.target, p.1 • unitDisk.indicator (annularReference48 δ) (Complex.polarCoord.symm p) := hpolar.symm
    _ = ∫ p in Ico δ 1 ×ˢ Ioo (-Real.pi) Real.pi, p.1⁻¹ := by
      rw [← integral_indicator hP, ← integral_indicator hE]
      exact integral_congr_ae (Filter.Eventually.of_forall (annular_polar_density49 δ hδ))
    _ = (∫ r : ℝ in Ico δ 1, r⁻¹)*(∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      rw [show (fun p : ℝ × ℝ => p.1⁻¹) = (fun p : ℝ × ℝ => p.1⁻¹*(1 : ℝ)) by funext p; simp]
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun r : ℝ => r⁻¹) (fun _ : ℝ => (1 : ℝ)) (Ico δ 1) (Ioo (-Real.pi) Real.pi)
    _ = _ := by rw [hrad,hangle]; ring

/-- A holomorphic germ has no antilinear part in its actual real derivative. -/
theorem holomorphic_antilinear_zero49 {G : ℂ → ℂ} {z a : ℂ}
    (h : HasDerivAt G a z) :
    (fderiv ℝ G z) 1+Complex.I*(fderiv ℝ G z) Complex.I = 0 := by
  have hr := h.hasFDerivAt.restrictScalars ℝ
  rw [hr.fderiv]
  change (1 : ℂ)*a+Complex.I*(Complex.I*a) = 0
  rw [one_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel]

/-- Cancellation of the three primitives on an open central disk yields the
    actual conformal-core condition, including at critical points. -/
theorem primitive_core_support49 {F V W X : ℂ → ℂ} {t δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : DifferentiableOn ℂ F unitDisk)
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) δ, V z = 0 ∧ W z = 0 ∧ X z = 0) :
    ∀ z : ℂ, (fderiv ℝ (primitiveDeform23 F V W X t) z) 1+
      Complex.I*(fderiv ℝ (primitiveDeform23 F V W X t) z) Complex.I = 0 ∨
      δ^2 ≤ referenceSq48 z := by
  intro z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) δ
  · have hu : z ∈ unitDisk := Metric.ball_subset_ball hδ1 hz
    have hF := ((hf z hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt
    have he : primitiveDeform23 F V W X t =ᶠ[𝓝 z] F := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      obtain ⟨hv,hw',hx⟩ := hc w hw
      exact primitive_deform_central23 hv hw' hx
    exact Or.inl (holomorphic_antilinear_zero49 (hF.congr_of_eventuallyEq he))
  · right
    rw [reference_sq_norm49]
    have hnorm : δ ≤ ‖z‖ := by
      apply le_of_not_gt
      intro hlt
      apply hz
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    nlinarith [mul_nonneg (sub_nonneg.mpr hnorm) (show 0 ≤ ‖z‖+δ by positivity)]

/-- Quantitative weight bound after actual polar integration. -/
theorem green_reference_log_bound49 {G H K : ℂ → ℂ} {k δ : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : ∀ᵐ z ∂(volume.restrict unitDisk),
      (fderiv ℝ G z) 1+Complex.I*(fderiv ℝ G z) Complex.I = 0 ∨ δ^2 ≤ referenceSq48 z)
    (hm : AEStronglyMeasurable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*
      ((gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2))
      (volume.restrict unitDisk)) :
    Integrable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*
      ((gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2))
      (volume.restrict unitDisk) ∧
    (∫ z, ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*
      ((gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2)
      ∂(volume.restrict unitDisk)) ≤
      (4*k^2/(1-k^2))*((2*Real.pi)*Real.log (1/δ)) := by
  have hbound := green_reference_supported48 h hb hk hk1 hδ hs hm
  rw [annular_reference_mass49 δ hδ hδ1] at hbound
  exact hbound

#print axioms reference_sq_norm49
#print axioms annular_polar_density49
#print axioms annular_reference_mass49
#print axioms holomorphic_antilinear_zero49
#print axioms primitive_core_support49
#print axioms green_reference_log_bound49
end BlochFresh
