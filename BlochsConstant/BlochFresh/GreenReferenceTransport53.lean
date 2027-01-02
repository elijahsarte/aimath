module

public import BlochFresh.GreenPolarIntegrability52

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BlochFresh

/-- The absolute Cartesian singular pairing has the same mass as the
    absolute radial pairing. The radial Jacobian cancels the pole. -/
theorem reference_absolute_mass53 (ψ : ℂ → ℝ) :
    (∫⁻ z in unitDisk, ENNReal.ofReal ‖actualDot45 referenceGreen48 ψ z‖) =
    ∫⁻ p : ℝ × ℝ in Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ‖polarWeak50 ψ p.swap‖ := by
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal p.2 • ENNReal.ofReal ‖actualDot45 referenceGreen48 ψ (p.2 • polarUnit50 p.1)‖ :=
      (polar_weighted_mass52 (fun z : ℂ => ENNReal.ofReal ‖actualDot45 referenceGreen48 ψ z‖)).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo :
        MeasurableSet (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1))] with p hp
      have he : p.2 * actualDot45 referenceGreen48 ψ (p.2 • polarUnit50 p.1) =
          polarWeak50 ψ p.swap :=
        reference_ray_pair50 ψ _ (polar_unit_norm50 p.1) _ hp.2.1
      change ENNReal.ofReal p.2 * ENNReal.ofReal ‖actualDot45 referenceGreen48 ψ (p.2 • polarUnit50 p.1)‖ =
        ENNReal.ofReal ‖polarWeak50 ψ p.swap‖
      rw [← he, norm_mul, Real.norm_eq_abs p.2, abs_of_pos hp.2.1, ENNReal.ofReal_mul hp.2.1.le]

/-- Polar absolute integrability is sufficient for actual Cartesian
    integrability, rather than just an identity of Bochner integrals. -/
theorem reference_pair_integrable53 (ψ : ℂ → ℝ)
    (hm : AEStronglyMeasurable (actualDot45 referenceGreen48 ψ) (volume.restrict unitDisk))
    (hi : IntegrableOn (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)) :
    Integrable (actualDot45 referenceGreen48 ψ) (volume.restrict unitDisk) := by
  refine ⟨hm, (hasFiniteIntegral_iff_norm (actualDot45 referenceGreen48 ψ)).2 ?_⟩
  rw [reference_absolute_mass53 ψ]
  exact (hasFiniteIntegral_iff_norm (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)).1 hi.2

/-- Both the actual composed weak identity and its integrability follow
    from Cartesian gradient energy and the regular central region. -/
theorem composed_reference_energy53 (K : ℂ → ℂ) (ψ : ℂ → ℝ) {L : NNReal}
    (hψ : LipschitzWith L ψ) (hzero : K 0 = 0)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hE : Integrable (actualDot45 (fun w => ψ (K w)) (fun w => ψ (K w))) (volume.restrict unitDisk))
    (hmE : AEStronglyMeasurable (polarEnergy52 (fun w => ψ (K w)))
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)))
    (hmW : AEStronglyMeasurable (fun p : ℝ × ℝ => polarWeak50 (fun w => ψ (K w)) p.swap)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)))
    (hmN : AEStronglyMeasurable (actualDot45 referenceGreen48 (fun w => ψ (K w))) (volume.restrict unitDisk))
    (hcore : ∀ θ r : ℝ, 0 < r → r < δ →
      actualDot45 (fun w => ψ (K w)) (fun w => ψ (K w)) (r • polarUnit50 θ) ≤ M)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ (K u) = 0)
    (hK : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      AbsolutelyContinuousOnInterval (fun r : ℝ => K (r • polarUnit50 θ)) 0 1)
    (hd : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      DifferentiableAt ℝ (fun z => ψ (K z)) (r • polarUnit50 θ)) :
    Integrable (actualDot45 referenceGreen48 (fun w => ψ (K w))) (volume.restrict unitDisk) ∧
      (∫ z, actualDot45 referenceGreen48 (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) =
        (2*Real.pi)*ψ 0 := by
  have hi := polar_weak_integrable52 (fun w => ψ (K w)) δ M hδ hM hE hmE hmW hcore
  exact ⟨reference_pair_integrable53 (fun w => ψ (K w)) hmN hi,
    composed_reference_weak51 K ψ hψ hzero hb hK hd hi⟩

/-- The genuine Green correction weak equation, with the singular reference
    pairing and both regular pairings derived from energy estimates. -/
theorem green_reference_correction53 {G H K : ℂ → ℂ}
    (h : FactorDerivativeData32 G H K) (ψ : ℂ → ℝ)
    (hdiff : Differentiable ℝ ψ) (hc : Continuous (fderiv ℝ ψ))
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 P (K z))
    (hR : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 A z)
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*actualDot45 referenceGreen48 ψ (K z) ∂(volume.restrict unitDisk)) =
      (∫ z, actualDot45 referenceGreen48 ψ z ∂(volume.restrict unitDisk)))
    (href : Integrable (actualDot45 referenceGreen48 (fun w => ψ (K w))) (volume.restrict unitDisk) ∧
      (∫ z, actualDot45 referenceGreen48 (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) = (2*Real.pi)*ψ 0)
    (hU : Integrable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48)) (volume.restrict unitDisk))
    (hTest : Integrable (actualEnergy45 G (fun w => ψ (K w))) (volume.restrict unitDisk))
    (hW : Integrable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*((gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2))
      (volume.restrict unitDisk))
    (hm : AEStronglyMeasurable (actualMixed45 G (correction45 K referenceGreen48 referenceGreen48)
      (fun w => ψ (K w))) (volume.restrict unitDisk))
    (hf : AEStronglyMeasurable (actualForcing45 G referenceGreen48 (fun w => ψ (K w))) (volume.restrict unitDisk)) :
    (∫ z, actualMixed45 G (correction45 K referenceGreen48 referenceGreen48) (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) =
      -(∫ z, actualForcing45 G referenceGreen48 (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) := by
  have hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z) :=
    Filter.Eventually.of_forall (fun z => ⟨fderiv ℝ ψ (K z), (hdiff (K z)).hasFDerivAt⟩)
  obtain ⟨hM,hF⟩ := green_actual_pair_integrable46 h referenceGreen48
    (correction45 K referenceGreen48 referenceGreen48) (fun w => ψ (K w)) hU hTest hW hm hf
  exact green_actual_weak45 h referenceGreen48 referenceGreen48 ψ ((2*Real.pi)*ψ 0)
    hg hψ hR harea (reference_weak50 ψ hdiff hc hb) href.2 href.1 hM hF

#print axioms reference_absolute_mass53
#print axioms reference_pair_integrable53
#print axioms composed_reference_energy53
#print axioms green_reference_correction53
end BlochFresh
