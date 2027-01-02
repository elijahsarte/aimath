module

public import BlochFresh.GreenReferenceWeak50
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- The radial test identity only needs absolute continuity and the a.e.
    identification of the derivative, not global C1 regularity. -/
theorem reference_radial_acl51 (ψ : ℂ → ℝ) (θ : ℝ)
    (ha : AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (r • polarUnit50 θ)) 0 1)
    (hd : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      HasDerivAt (fun s : ℝ => ψ (s • polarUnit50 θ))
        (-polarWeak50 ψ (r,θ)) r)
    (hb : ψ (polarUnit50 θ) = 0) :
    (∫ r : ℝ in Ioo 0 1, polarWeak50 ψ (r,θ)) = ψ 0 := by
  have hFTC := ha.integral_deriv_eq_sub
  have hset : (∫ r : ℝ in Ioo 0 1, deriv (fun s : ℝ => ψ (s • polarUnit50 θ)) r) = -ψ 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), hFTC,
      one_smul, zero_smul, hb, zero_sub]
  have he : (∫ r : ℝ in Ioo 0 1, polarWeak50 ψ (r,θ)) =
      ∫ r : ℝ in Ioo 0 1, -deriv (fun s : ℝ => ψ (s • polarUnit50 θ)) r := by
    apply integral_congr_ae
    filter_upwards [hd] with r hr
    rw [hr.deriv, neg_neg]
  rw [he, integral_neg, hset, neg_neg]

/-- A pointwise radial chain rule needs only differentiability at that point. -/
theorem reference_ray_at51 (ψ : ℂ → ℝ) (r θ : ℝ)
    (hψ : DifferentiableAt ℝ ψ (r • polarUnit50 θ)) :
    HasDerivAt (fun s : ℝ => ψ (s • polarUnit50 θ)) (-polarWeak50 ψ (r,θ)) r := by
  have hr : HasDerivAt (fun s : ℝ => s • polarUnit50 θ) (polarUnit50 θ) r := by
    simpa using (hasDerivAt_id r).smul_const (polarUnit50 θ)
  have h : HasDerivAt (fun s : ℝ => ψ (s • polarUnit50 θ))
      ((fderiv ℝ ψ (r • polarUnit50 θ)) (polarUnit50 θ)) r :=
    hψ.hasFDerivAt.comp_hasDerivAt r hr
  rw [scalar_cartesian43] at h
  simpa only [polarWeak50, neg_neg, gradX44, gradY44] using h

/-- A Lipschitz target test preserves absolute continuity of the factor
    chart on each radial line. No global smoothness of the chart is needed. -/
theorem composed_radial_acl51 (K : ℂ → ℂ) (ψ : ℂ → ℝ) {L : NNReal}
    (hψ : LipschitzWith L ψ) (θ : ℝ)
    (hK : AbsolutelyContinuousOnInterval (fun r : ℝ => K (r • polarUnit50 θ)) 0 1) :
    AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (K (r • polarUnit50 θ))) 0 1 := by
  exact hψ.comp_absolutelyContinuousOnInterval hK

/-- Absolute continuity on almost all rays suffices for the disk weak
    equation. Joint polar integrability and the a.e. radial chain rule are
    explicit inputs, to be discharged for the QC test family. -/
theorem reference_weak_acl51 (ψ : ℂ → ℝ)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0)
    (hacl : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (r • polarUnit50 θ)) 0 1)
    (hder : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      HasDerivAt (fun s : ℝ => ψ (s • polarUnit50 θ)) (-polarWeak50 ψ (r,θ)) r)
    (hint : IntegrableOn (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)) :
    (∫ z, actualDot45 referenceGreen48 ψ z ∂(volume.restrict unitDisk)) =
      (2*Real.pi)*ψ 0 := by
  have hD : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hE : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  have hpolar := Complex.integral_comp_polarCoord_symm (unitDisk.indicator (actualDot45 referenceGreen48 ψ))
  calc
    _ = ∫ z, unitDisk.indicator (actualDot45 referenceGreen48 ψ) z := (integral_indicator hD).symm
    _ = ∫ p in polarCoord.target, p.1 • unitDisk.indicator (actualDot45 referenceGreen48 ψ) (Complex.polarCoord.symm p) := hpolar.symm
    _ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, polarWeak50 ψ p := by
      rw [← integral_indicator hP, ← integral_indicator hE]
      exact integral_congr_ae (Filter.Eventually.of_forall (polar_weak_density50 ψ))
    _ = ∫ p in Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1, polarWeak50 ψ p.swap := by
      rw [Measure.volume_eq_prod]
      exact (setIntegral_prod_swap (Ioo (0 : ℝ) 1) (Ioo (-Real.pi) Real.pi) (polarWeak50 ψ)).symm
    _ = ∫ θ : ℝ in Ioo (-Real.pi) Real.pi, ∫ r : ℝ in Ioo 0 1, polarWeak50 ψ (r,θ) := by
      rw [Measure.volume_eq_prod] at hint ⊢
      exact setIntegral_prod (fun p : ℝ × ℝ => polarWeak50 ψ p.swap) hint
    _ = ∫ θ : ℝ in Ioo (-Real.pi) Real.pi, ψ 0 := by
      apply integral_congr_ae
      filter_upwards [hacl,hder] with θ ha hd
      exact reference_radial_acl51 ψ θ ha hd (hb (polarUnit50 θ) (polar_unit_norm50 θ))
    _ = _ := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
      ring

/-- Discharge both ray hypotheses for the actual composed test using an ACL
    factor and a.e. real differentiability of the composition on radial lines. -/
theorem composed_reference_weak51 (K : ℂ → ℂ) (ψ : ℂ → ℝ) {L : NNReal}
    (hψ : LipschitzWith L ψ) (hzero : K 0 = 0)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ (K u) = 0)
    (hK : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      AbsolutelyContinuousOnInterval (fun r : ℝ => K (r • polarUnit50 θ)) 0 1)
    (hd : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      DifferentiableAt ℝ (fun z => ψ (K z)) (r • polarUnit50 θ))
    (hi : IntegrableOn (fun p : ℝ × ℝ => polarWeak50 (fun z => ψ (K z)) p.swap)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)) :
    (∫ z, actualDot45 referenceGreen48 (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) =
      (2*Real.pi)*ψ 0 := by
  have hacl : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (K (r • polarUnit50 θ))) 0 1 := by
    filter_upwards [hK] with θ hθ
    exact composed_radial_acl51 K ψ hψ θ hθ
  have hder : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      HasDerivAt (fun s : ℝ => ψ (K (s • polarUnit50 θ)))
        (-polarWeak50 (fun z => ψ (K z)) (r,θ)) r := by
    filter_upwards [hd] with θ hθ
    filter_upwards [hθ] with r hr
    exact reference_ray_at51 (fun z => ψ (K z)) r θ hr
  have he := reference_weak_acl51 (fun z => ψ (K z)) hb hacl hder hi
  simpa only [hzero] using he

#print axioms reference_radial_acl51
#print axioms reference_ray_at51
#print axioms composed_radial_acl51
#print axioms reference_weak_acl51
#print axioms composed_reference_weak51
end BlochFresh
