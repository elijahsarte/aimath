module

public import BlochFresh.GreenPolar49
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- The radial derivative of a genuinely differentiable test, in Cartesian form. -/
theorem reference_ray_deriv50 (ψ : ℂ → ℝ) (hψ : Differentiable ℝ ψ)
    (u : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (s • u))
      (u.re * gradX44 ψ (r • u) + u.im * gradY44 ψ (r • u)) r := by
  have hr : HasDerivAt (fun s : ℝ => s • u) u r := by
    simpa using (hasDerivAt_id r).smul_const u
  have h : HasDerivAt (fun s : ℝ => ψ (s • u)) ((fderiv ℝ ψ (r • u)) u) r :=
    (hψ (r • u)).hasFDerivAt.comp_hasDerivAt r hr
  rw [scalar_cartesian43] at h
  exact h

/-- The singular Cartesian reference pairing times the radial Jacobian is
    exactly minus the radial test derivative, for every positive radius. -/
theorem reference_ray_pair50 (ψ : ℂ → ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (r : ℝ) (hr : 0 < r) :
    r * actualDot45 referenceGreen48 ψ (r • u) =
      -(u.re * gradX44 ψ (r • u) + u.im * gradY44 ψ (r • u)) := by
  have hs : referenceSq48 (r • u) = r^2 := by
    rw [reference_sq_norm49, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hp : 0 < referenceSq48 (r • u) := by rw [hs]; positivity
  obtain ⟨hx,hy⟩ := reference_gradient48 (r • u) hp
  unfold actualDot45
  rw [hx,hy,hs]
  have hreal : (r • u).re = r*u.re := by simp
  have himag : (r • u).im = r*u.im := by simp
  rw [hreal,himag]
  field_simp [ne_of_gt hr]
  ring

/-- Unit polar direction, including endpoints of the angle interval. -/
def polarUnit50 (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ)*Complex.I

theorem polar_unit_norm50 (θ : ℝ) : ‖polarUnit50 θ‖ = 1 := by
  have he : Complex.polarCoord.symm (1,θ) = polarUnit50 θ := by
    rw [Complex.polarCoord_symm_apply]
    simp [polarUnit50]
  rw [← he, Complex.norm_polarCoord_symm]
  norm_num

theorem polar_ray50 (p : ℝ × ℝ) : Complex.polarCoord.symm p = p.1 • polarUnit50 p.2 := by
  rw [Complex.polarCoord_symm_apply]
  change (p.1 : ℂ) * polarUnit50 p.2 = p.1 • polarUnit50 p.2
  apply Complex.ext
  · rw [Complex.mul_re]
    simp
  · rw [Complex.mul_im]
    simp

/-- Exact cancellation of the polar Jacobian, now for the weak pairing and
    not the squared reference energy. -/
def polarWeak50 (ψ : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -((polarUnit50 p.2).re * gradX44 ψ (p.1 • polarUnit50 p.2) +
    (polarUnit50 p.2).im * gradY44 ψ (p.1 • polarUnit50 p.2))

theorem polar_weak_density50 (ψ : ℂ → ℝ) (p : ℝ × ℝ) :
    polarCoord.target.indicator (fun q : ℝ × ℝ => q.1 •
      unitDisk.indicator (actualDot45 referenceGreen48 ψ) (Complex.polarCoord.symm q)) p =
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator (polarWeak50 ψ) p := by
  by_cases hp : p ∈ polarCoord.target
  · have hp' : 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := by
      simpa only [polarCoord_target, mem_prod, mem_Ioi] using hp
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp'.1]
    have hm : Complex.polarCoord.symm p ∈ unitDisk ↔ p.1 < 1 := by
      simp only [unitDisk, Metric.mem_ball, dist_zero_right, hn]
    rw [indicator_of_mem hp]
    change p.1 • unitDisk.indicator (actualDot45 referenceGreen48 ψ) (Complex.polarCoord.symm p) = _
    by_cases hr : p.1 < 1
    · have he : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp'.1,hr⟩,hp'.2⟩
      rw [indicator_of_mem (hm.mpr hr), indicator_of_mem he, smul_eq_mul, polar_ray50]
      exact reference_ray_pair50 ψ _ (polar_unit_norm50 p.2) _ hp'.1
    · have he : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr h.1.2
      rw [indicator_of_notMem (fun h => hr (hm.mp h)), indicator_of_notMem he, smul_zero]
  · have he : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      intro h
      apply hp
      rw [polarCoord_target]
      exact ⟨h.1.1,h.2⟩
    rw [indicator_of_notMem hp, indicator_of_notMem he]

/-- Radial weak integral for a continuously differentiable test vanishing on
    the boundary, using the one-dimensional fundamental theorem of calculus. -/
theorem reference_radial_test50 (ψ : ℂ → ℝ) (hψ : Differentiable ℝ ψ)
    (hc : Continuous (fderiv ℝ ψ)) (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0)
    (θ : ℝ) : (∫ r : ℝ in Ioo 0 1, polarWeak50 ψ (r,θ)) = ψ 0 := by
  let u := polarUnit50 θ
  let d : ℝ → ℝ := fun r => u.re * gradX44 ψ (r • u) + u.im * gradY44 ψ (r • u)
  have hline : Continuous (fun r : ℝ => r • u) := continuous_id.smul continuous_const
  have hd : Continuous d := by
    unfold d gradX44 gradY44
    exact (continuous_const.mul ((hc.comp hline).clm_apply continuous_const)).add
      (continuous_const.mul ((hc.comp hline).clm_apply continuous_const))
  have hi : (∫ r : ℝ in (0 : ℝ)..1, d r) = ψ ((1 : ℝ) • u) - ψ ((0 : ℝ) • u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => reference_ray_deriv50 ψ hψ u r)
      (hd.intervalIntegrable 0 1)
  have hset : (∫ r : ℝ in Ioo 0 1, d r) = -ψ 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), hi,
      one_smul, zero_smul, hb u (polar_unit_norm50 θ), zero_sub]
  change (∫ r : ℝ in Ioo 0 1, -d r) = ψ 0
  rw [integral_neg, hset, neg_neg]

/-- The actual disk reference Green weak equation for C¹ boundary-zero
    tests. The polar integrand is continuous even at radius zero. -/
theorem reference_weak50 (ψ : ℂ → ℝ) (hψ : Differentiable ℝ ψ)
    (hc : Continuous (fderiv ℝ ψ)) (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0) :
    (∫ z, actualDot45 referenceGreen48 ψ z ∂(volume.restrict unitDisk)) =
      (2*Real.pi)*ψ 0 := by
  have hD : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hE : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  have hunit : Continuous polarUnit50 := by unfold polarUnit50; fun_prop
  have harg : Continuous (fun p : ℝ × ℝ => p.1 • polarUnit50 p.2) :=
    continuous_fst.smul (hunit.comp continuous_snd)
  have hgradX : Continuous (fun p : ℝ × ℝ => gradX44 ψ (p.1 • polarUnit50 p.2)) :=
    (hc.comp harg).clm_apply continuous_const
  have hgradY : Continuous (fun p : ℝ × ℝ => gradY44 ψ (p.1 • polarUnit50 p.2)) :=
    (hc.comp harg).clm_apply continuous_const
  have hw : Continuous (fun p : ℝ × ℝ => polarWeak50 ψ p.swap) := by
    have h : Continuous (polarWeak50 ψ) := by
      unfold polarWeak50
      exact (((Complex.continuous_re.comp (hunit.comp continuous_snd)).mul hgradX).add
        ((Complex.continuous_im.comp (hunit.comp continuous_snd)).mul hgradY)).neg
    exact h.comp continuous_swap
  have hint : IntegrableOn (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1) := by
    have hK : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hclosed : IntegrableOn (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
        (Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1) :=
      ContinuousOn.integrableOn_compact (μ := volume) hK hw.continuousOn
    exact hclosed.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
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
      filter_upwards with θ
      exact reference_radial_test50 ψ hψ hc hb θ
    _ = _ := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
      ring

#print axioms reference_ray_deriv50
#print axioms reference_ray_pair50
#print axioms polar_unit_norm50
#print axioms polar_ray50
#print axioms polar_weak_density50
#print axioms reference_radial_test50
#print axioms reference_weak50
end BlochFresh
