module

public import BlochFresh.GreenConformalSupport47

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- The disk reference Green function, written in real Cartesian coordinates. -/
def referenceSq48 (z : ℂ) : ℝ := z.re*z.re+z.im*z.im

def referenceGreen48 (z : ℂ) : ℝ := (-1/2 : ℝ)*Real.log (referenceSq48 z)

/-- Explicit classical gradient away from the pole, obtained by the real
    Fréchet chain rule, not by a gradient hypothesis. -/
theorem reference_gradient48 (z : ℂ) (hz : 0 < referenceSq48 z) :
    gradX44 referenceGreen48 z = -z.re/referenceSq48 z ∧
    gradY44 referenceGreen48 z = -z.im/referenceSq48 z := by
  have hr : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hq := (hr.fun_mul hr).add (hi.fun_mul hi)
  change HasFDerivAt referenceSq48 _ z at hq
  have hl := (hq.log (ne_of_gt hz)).const_mul (-1/2 : ℝ)
  change HasFDerivAt referenceGreen48 _ z at hl
  unfold gradX44 gradY44
  rw [hl.fderiv]
  constructor <;> simp [div_eq_mul_inv, smul_eq_mul] <;> ring

/-- The singular reference has squared gradient 1/|z|². -/
theorem reference_energy48 (z : ℂ) (hz : 0 < referenceSq48 z) :
    (gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2 = (referenceSq48 z)⁻¹ := by
  obtain ⟨hx,hy⟩ := reference_gradient48 z hz
  rw [hx,hy]
  field_simp [ne_of_gt hz]
  unfold referenceSq48
  ring

/-- A bounded continuous cutoff of the actual reference energy. It agrees
    exactly with the singular density outside the conformal core. -/
def localizedReference48 (δ : ℝ) (z : ℂ) : ℝ := (max (δ^2) (referenceSq48 z))⁻¹

theorem localized_reference_bound48 (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    0 ≤ localizedReference48 δ z ∧ localizedReference48 δ z ≤ (δ^2)⁻¹ := by
  have hp : 0 < δ^2 := by positivity
  have hq : 0 < max (δ^2) (referenceSq48 z) := lt_of_lt_of_le hp (le_max_left _ _)
  unfold localizedReference48
  exact ⟨(inv_pos.mpr hq).le, (inv_le_inv₀ hq hp).2 (le_max_left _ _)⟩

theorem localized_reference_agrees48 (δ : ℝ) (hδ : 0 < δ) (z : ℂ)
    (hz : δ^2 ≤ referenceSq48 z) :
    (gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2 = localizedReference48 δ z := by
  have hp : 0 < referenceSq48 z := lt_of_lt_of_le (by positivity) hz
  rw [reference_energy48 z hp,localizedReference48,max_eq_right hz]

/-- The cutoff is integrable for every finite measure, with no global
    square-integrability assertion at the pole. -/
theorem localized_reference_integrable48 (μ : Measure ℂ) [IsFiniteMeasure μ]
    (δ : ℝ) (hδ : 0 < δ) : Integrable (localizedReference48 δ) μ := by
  have hq : Continuous referenceSq48 := by
    unfold referenceSq48
    fun_prop
  have hc : Continuous (fun z : ℂ => max (δ^2) (referenceSq48 z)) := continuous_const.max hq
  have hn : ∀ z : ℂ, max (δ^2) (referenceSq48 z) ≠ 0 := fun z =>
    ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have hl : Continuous (localizedReference48 δ) := hc.inv₀ hn
  have hi : Integrable (fun _ : ℂ => (δ^2)⁻¹) μ := integrable_const _
  apply hi.mono' hl.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (localized_reference_bound48 δ hδ z).1]
  exact (localized_reference_bound48 δ hδ z).2

/-- Annular cutoff: unlike the continuous extension, it contributes
    no spurious energy inside the conformal core. -/
def annularReference48 (δ : ℝ) (z : ℂ) : ℝ :=
  Set.indicator {w : ℂ | δ^2 ≤ referenceSq48 w} (localizedReference48 δ) z

theorem annular_reference_integrable48 (μ : Measure ℂ) [IsFiniteMeasure μ]
    (δ : ℝ) (hδ : 0 < δ) : Integrable (annularReference48 δ) μ := by
  have hq : Continuous referenceSq48 := by
    unfold referenceSq48
    fun_prop
  exact (localized_reference_integrable48 μ δ hδ).indicator
    (measurableSet_le measurable_const hq.measurable)

theorem annular_reference_agrees48 (δ : ℝ) (hδ : 0 < δ) (z : ℂ)
    (hz : δ^2 ≤ referenceSq48 z) :
    (gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2 = annularReference48 δ z := by
  unfold annularReference48
  rw [Set.indicator_of_mem (show z ∈ {w : ℂ | δ^2 ≤ referenceSq48 w} from hz)]
  exact localized_reference_agrees48 δ hδ z hz

/-- Given a conformal central disk, derive the actual reference-energy
    localization and its finite bound using the true logarithmic function. -/
theorem green_reference_supported48 {G H K : ℂ → ℂ} {k δ : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ)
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
      (4*k^2/(1-k^2))*(∫ z, annularReference48 δ z ∂(volume.restrict unitDisk)) := by
  let : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hL := annular_reference_integrable48 (volume.restrict unitDisk) δ hδ
  have hLn : ∀ᵐ z ∂(volume.restrict unitDisk), 0 ≤ annularReference48 δ z := by
    filter_upwards with z
    by_cases hz : z ∈ {w : ℂ | δ^2 ≤ referenceSq48 w}
    · unfold annularReference48
      rw [Set.indicator_of_mem hz]
      exact (localized_reference_bound48 δ hδ z).1
    · unfold annularReference48
      rw [Set.indicator_of_notMem hz]
  have hsup : ∀ᵐ z ∂(volume.restrict unitDisk),
      (fderiv ℝ G z) 1+Complex.I*(fderiv ℝ G z) Complex.I = 0 ∨
        (gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2 = annularReference48 δ z := by
    filter_upwards [hs] with z hz
    rcases hz with hz|hz
    · exact Or.inl hz
    · exact Or.inr (annular_reference_agrees48 δ hδ z hz)
  exact green_factor_supported_weight47 h hb hk hk1 referenceGreen48 (annularReference48 δ)
    hL hLn hsup hm

#print axioms reference_gradient48
#print axioms reference_energy48
#print axioms localized_reference_bound48
#print axioms localized_reference_agrees48
#print axioms localized_reference_integrable48
#print axioms annular_reference_integrable48
#print axioms annular_reference_agrees48
#print axioms green_reference_supported48
end BlochFresh
