module

public import BlochFresh.GreenActualCorrection45

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Trace excess is nonnegative for any positive determinant-one tensor. -/
theorem green_trace_nonneg46 (a b c : ℝ) (ha : 0 < a) (hd : a*c-b^2 = 1) :
    0 ≤ a+c-2 := by
  have hc : 0 < c := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos ha.le hn
    nlinarith only [hd,h,sq_nonneg b]
  by_contra! hn
  have hp : 0 < (2-(a+c))*(2+(a+c)) := by
    apply mul_pos <;> linarith
  nlinarith only [hp,hd,sq_nonneg (a-c),sq_nonneg b]

/-- Singular reference energy is needed only where the tensor is not the
    identity. N is the true squared reference gradient and L its localized
    squared gradient; equality is required only on deformation support. -/
theorem green_supported_weight46 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c N L : α → ℝ) (M : ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (ht : ∀ᵐ z ∂μ, a z+c z-2 ≤ M)
    (hN : ∀ᵐ z ∂μ, 0 ≤ N z) (hL : Integrable L μ)
    (hs : ∀ᵐ z ∂μ, a z+c z-2 = 0 ∨ N z = L z)
    (hLn : ∀ᵐ z ∂μ, 0 ≤ L z) (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable (fun z => (a z+c z-2)*N z) μ) :
    Integrable (fun z => (a z+c z-2)*N z) μ ∧
      (∫ z, (a z+c z-2)*N z ∂μ) ≤ M*(∫ z, L z ∂μ) := by
  have hbound : ∀ᵐ z ∂μ, 0 ≤ (a z+c z-2)*N z ∧ (a z+c z-2)*N z ≤ M*L z := by
    filter_upwards [ha,hd,ht,hN,hs,hLn] with z hza hzd hzt hn hz hl
    constructor
    · exact mul_nonneg (green_trace_nonneg46 _ _ _ hza hzd) hn
    · rcases hz with hz|hz
      · rw [hz,zero_mul]
        exact mul_nonneg hM hl
      · rw [hz]
        exact mul_le_mul_of_nonneg_right hzt hl
  have hi := green_energy_integrable41 μ _ L M hL hm hbound
  have hle : ∀ᵐ z ∂μ, (a z+c z-2)*N z ≤ M*L z := by
    filter_upwards [hbound] with z hz
    exact hz.2
  have hc := integral_mono_ae hi (hL.const_mul M) hle
  rw [integral_const_mul] at hc
  exact ⟨hi,hc⟩

/-- Integrability of the two actual correction pairings follows from
    the two genuine energies and the localized reference weight. -/
theorem green_actual_pair_integrable46 {G H K : ℂ → ℂ}
    (h : FactorDerivativeData32 G H K) (R U ψ : ℂ → ℝ)
    (hU : Integrable (actualEnergy45 G U) (volume.restrict unitDisk))
    (hψ : Integrable (actualEnergy45 G ψ) (volume.restrict unitDisk))
    (hW : Integrable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*((gradX44 R z)^2+(gradY44 R z)^2))
      (volume.restrict unitDisk))
    (hm : AEStronglyMeasurable (actualMixed45 G U ψ) (volume.restrict unitDisk))
    (hf : AEStronglyMeasurable (actualForcing45 G R ψ) (volume.restrict unitDisk)) :
    Integrable (actualMixed45 G U ψ) (volume.restrict unitDisk) ∧
      Integrable (actualForcing45 G R ψ) (volume.restrict unitDisk) := by
  let μ := volume.restrict unitDisk
  let a := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).1
  let b := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.1
  let c := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.2
  have ha : ∀ᵐ z ∂μ, 0 < a z := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.1
  have hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1 := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.2
  have hn : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2 := by
    filter_upwards [hd] with z hz
    rw [hz]
    norm_num
  exact ⟨green_mixed_integrable41 μ a b c (gradX44 U) (gradY44 U)
      (gradX44 ψ) (gradY44 ψ) ha hn hU hψ hm,
    green_forcing_integrable41 μ a b c (gradX44 R) (gradY44 R)
      (gradX44 ψ) (gradY44 ψ) ha hd hW hψ hf⟩

#print axioms green_trace_nonneg46
#print axioms green_supported_weight46
#print axioms green_actual_pair_integrable46
end BlochFresh
