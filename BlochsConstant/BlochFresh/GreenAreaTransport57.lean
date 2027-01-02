module

public import BlochFresh.GreenMeasurableCore56

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BlochFresh

/-- The nonnegative area formula is a single explicit analytic obligation.
    It is not inferred merely from a.e. differentiability or positive Jacobian. -/
def NonnegativeArea57 (K : ℂ → ℂ) : Prop :=
  ∀ F : ℂ → ℝ≥0∞, Measurable F →
    (∫⁻ z in unitDisk, ENNReal.ofReal (realJacobian32 (fderiv ℝ K z)) * F (K z)) =
      ∫⁻ z in unitDisk, F z

theorem jacobian_nonneg57 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K) :
    ∀ᵐ z ∂(volume.restrict unitDisk), 0 ≤ realJacobian32 (fderiv ℝ K z) := by
  filter_upwards [h] with z hz
  obtain ⟨D,_,hD,_,hdet,_,_,_⟩ := hz
  rw [hD.fderiv]
  exact hdet.le

/-- Transport absolute mass, with no appeal to a possibly undefined signed
    Bochner integral. -/
theorem area_absolute_mass57 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ha : NonnegativeArea57 K) (f : ℂ → ℝ) (hf : Measurable f) :
    (∫⁻ z in unitDisk, ENNReal.ofReal ‖realJacobian32 (fderiv ℝ K z) * f (K z)‖) =
      ∫⁻ z in unitDisk, ENNReal.ofReal ‖f z‖ := by
  calc
    _ = ∫⁻ z in unitDisk, ENNReal.ofReal (realJacobian32 (fderiv ℝ K z)) * ENNReal.ofReal ‖f (K z)‖ := by
      apply lintegral_congr_ae
      filter_upwards [jacobian_nonneg57 h] with z hz
      rw [norm_mul, Real.norm_eq_abs (realJacobian32 (fderiv ℝ K z)), abs_of_nonneg hz,
        ENNReal.ofReal_mul hz]
    _ = _ := ha (fun z => ENNReal.ofReal ‖f z‖) hf.norm.ennreal_ofReal

/-- A measurable chart and the nonnegative area formula transport L1
    fields, including the constant field that controls total Jacobian mass. -/
theorem area_integrable57 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ha : NonnegativeArea57 K) (hK : ContinuousOn K unitDisk) (f : ℂ → ℝ) (hf : Measurable f)
    (hi : Integrable f (volume.restrict unitDisk)) :
    Integrable (fun z => realJacobian32 (fderiv ℝ K z) * f (K z)) (volume.restrict unitDisk) := by
  refine ⟨((derivative_entries_measurable56 K).1.aemeasurable.mul
      (hf.comp_aemeasurable (hK.aemeasurable Metric.isOpen_ball.measurableSet))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm (fun z => realJacobian32 (fderiv ℝ K z) * f (K z))).2 ?_⟩
  rw [area_absolute_mass57 h ha f hf]
  exact (hasFiniteIntegral_iff_norm f).1 hi.2

theorem jacobian_integrable57 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ha : NonnegativeArea57 K) (hK : ContinuousOn K unitDisk) :
    Integrable (fun z => realJacobian32 (fderiv ℝ K z)) (volume.restrict unitDisk) := by
  let : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hconst : Integrable (fun _ : ℂ => (1 : ℝ)) (volume.restrict unitDisk) := integrable_const 1
  simpa only [mul_one] using area_integrable57 h ha hK (fun _ => (1 : ℝ)) measurable_const hconst

/-- The signed area formula follows by transporting positive and negative
    parts separately, after integrability has been established. -/
theorem area_signed57 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ha : NonnegativeArea57 K) (hK : ContinuousOn K unitDisk) (f : ℂ → ℝ) (hf : Measurable f)
    (hi : Integrable f (volume.restrict unitDisk)) :
    (∫ z in unitDisk, realJacobian32 (fderiv ℝ K z) * f (K z)) = ∫ z in unitDisk, f z := by
  have hp : (∫⁻ z in unitDisk, ENNReal.ofReal (realJacobian32 (fderiv ℝ K z) * f (K z))) =
      ∫⁻ z in unitDisk, ENNReal.ofReal (f z) := by
    calc
      _ = ∫⁻ z in unitDisk, ENNReal.ofReal (realJacobian32 (fderiv ℝ K z)) * ENNReal.ofReal (f (K z)) := by
        apply lintegral_congr_ae
        filter_upwards [jacobian_nonneg57 h] with z hz
        exact ENNReal.ofReal_mul hz
      _ = _ := ha (fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal
  have hn : (∫⁻ z in unitDisk, ENNReal.ofReal (-(realJacobian32 (fderiv ℝ K z) * f (K z)))) =
      ∫⁻ z in unitDisk, ENNReal.ofReal (-f z) := by
    calc
      _ = ∫⁻ z in unitDisk, ENNReal.ofReal (realJacobian32 (fderiv ℝ K z)) * ENNReal.ofReal (-f (K z)) := by
        apply lintegral_congr_ae
        filter_upwards [jacobian_nonneg57 h] with z hz
        rw [← mul_neg, ENNReal.ofReal_mul hz]
      _ = _ := ha (fun z => ENNReal.ofReal (-f z)) hf.neg.ennreal_ofReal
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (area_integrable57 h ha hK f hf hi),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hp, hn]

/-- Finite target test energy supplies both actual pullback tensor energy
    and actual Euclidean gradient energy via a single area premise. -/
theorem green_test_area57 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (ha : NonnegativeArea57 K) (hK : ContinuousOn K unitDisk)
    (ψ : ℂ → ℝ) (hd : Differentiable ℝ ψ)
    (hi : Integrable (actualDot45 ψ ψ) (volume.restrict unitDisk)) :
    Integrable (actualEnergy45 G (fun z => ψ (K z))) (volume.restrict unitDisk) ∧
    Integrable (actualDot45 (fun z => ψ (K z)) (fun z => ψ (K z))) (volume.restrict unitDisk) := by
  have hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z) :=
    Filter.Eventually.of_forall (fun z => ⟨fderiv ℝ ψ (K z), (hd (K z)).hasFDerivAt⟩)
  have hmass := area_integrable57 h ha hK (actualDot45 ψ ψ) (actual_dot_measurable56 ψ ψ) hi
  exact ⟨green_actual_energy_integrable45 h ψ hψ hmass,
    green_actual_gradient_integrable45 h hb hk hk1 ψ hψ hmass
      (actual_dot_measurable56 _ _).aestronglyMeasurable⟩

/-- The correction energy no longer requires a separate finite Jacobian
    premise; the same area formula used for mixed transport supplies it. -/
theorem green_factor_core_area57 {G H K L : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1)
    (hG : AnalyticAt ℂ G 0) (hc : deriv G 0 ≠ 0)
    (hH : DifferentiableOn ℂ H unitDisk)
    (hK : ContinuousOn K unitDisk) (hL : ContinuousOn L unitDisk)
    (hK0 : K 0 = 0) (hL0 : L 0 = 0)
    (hfact : ∀ z ∈ unitDisk, H (K z) = G z)
    (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    (hright : ∀ z ∈ unitDisk, K (L z) = z)
    (ha : NonnegativeArea57 K) :
    Integrable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48))
      (volume.restrict unitDisk) := by
  exact green_factor_core_energy56 h hb hk hk1 hG hc hH hK hL hK0 hL0 hfact hleft hright
    (jacobian_integrable57 h ha hK)

/-- The actual weak correction equation uses the signed area identity
    and transported test energy obtained from the nonnegative area formula. -/
theorem green_reference_area57 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hbel : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (ha : NonnegativeArea57 K) (hK : ContinuousOn K unitDisk)
    (ψ : ℂ → ℝ) (hdiff : Differentiable ℝ ψ) (hc : Continuous (fderiv ℝ ψ))
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 P (K z))
    (hR : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 A z)
    (htarget : Integrable (actualDot45 referenceGreen48 ψ) (volume.restrict unitDisk))
    (hE : Integrable (actualDot45 ψ ψ) (volume.restrict unitDisk))
    (href : Integrable (actualDot45 referenceGreen48 (fun w => ψ (K w))) (volume.restrict unitDisk) ∧
      (∫ z, actualDot45 referenceGreen48 (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) = (2*Real.pi)*ψ 0)
    (hU : Integrable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48)) (volume.restrict unitDisk))
    (hW : Integrable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*((gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2))
      (volume.restrict unitDisk)) :
    (∫ z, actualMixed45 G (correction45 K referenceGreen48 referenceGreen48) (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) =
      -(∫ z, actualForcing45 G referenceGreen48 (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) := by
  have harea := area_signed57 h ha hK (actualDot45 referenceGreen48 ψ)
    (actual_dot_measurable56 referenceGreen48 ψ) htarget
  have hTest := (green_test_area57 h hbel hk hk1 ha hK ψ hdiff hE).1
  exact green_reference_correction53 h ψ hdiff hc hb hg hR harea href hU hTest hW
    (actual_mixed_measurable56 G _ _).aestronglyMeasurable
    (actual_forcing_measurable56 G _ _).aestronglyMeasurable

#print axioms jacobian_nonneg57
#print axioms area_absolute_mass57
#print axioms area_integrable57
#print axioms jacobian_integrable57
#print axioms area_signed57
#print axioms green_test_area57
#print axioms green_factor_core_area57
#print axioms green_reference_area57
end BlochFresh
