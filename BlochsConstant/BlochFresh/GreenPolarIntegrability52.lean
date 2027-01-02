module

public import BlochFresh.GreenRadialACL51

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BlochFresh

/-- Restricted polar mass, including the radial Jacobian. -/
theorem polar_disk_density52 (E : ℂ → ℝ≥0∞) (p : ℝ × ℝ) :
    polarCoord.target.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1 •
      unitDisk.indicator E (Complex.polarCoord.symm q)) p =
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
      (fun q : ℝ × ℝ => ENNReal.ofReal q.1 • E (q.1 • polarUnit50 q.2)) p := by
  by_cases hp : p ∈ polarCoord.target
  · have hp' : 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := by
      simpa only [polarCoord_target, mem_prod, mem_Ioi] using hp
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp'.1]
    have hm : Complex.polarCoord.symm p ∈ unitDisk ↔ p.1 < 1 := by
      simp only [unitDisk, Metric.mem_ball, dist_zero_right, hn]
    rw [indicator_of_mem hp]
    change ENNReal.ofReal p.1 • unitDisk.indicator E (Complex.polarCoord.symm p) = _
    by_cases hr : p.1 < 1
    · have he : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp'.1,hr⟩,hp'.2⟩
      rw [indicator_of_mem (hm.mpr hr), indicator_of_mem he, polar_ray50]
    · have he : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr h.1.2
      rw [indicator_of_notMem (fun h => hr (hm.mp h)), indicator_of_notMem he, smul_zero]
  · have he : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
      intro h
      apply hp
      rw [polarCoord_target]
      exact ⟨h.1.1,h.2⟩
    rw [indicator_of_notMem hp, indicator_of_notMem he]

/-- Nonnegative polar mass is the Cartesian mass, even before integrability
    of a real-valued density has been established. -/
theorem polar_weighted_mass52 (E : ℂ → ℝ≥0∞) :
    (∫⁻ p : ℝ × ℝ in Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1,
      ENNReal.ofReal p.2 • E (p.2 • polarUnit50 p.1)) =
      ∫⁻ z in unitDisk, E z := by
  have hD : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hE : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 • E (p.1 • polarUnit50 p.2) := by
      simp only [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact lintegral_prod_swap (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • E (p.1 • polarUnit50 p.2))
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        unitDisk.indicator E (Complex.polarCoord.symm p) := by
      rw [← lintegral_indicator hE, ← lintegral_indicator hP]
      exact lintegral_congr (fun p => (polar_disk_density52 E p).symm)
    _ = ∫⁻ z, unitDisk.indicator E z := Complex.lintegral_comp_polarCoord_symm _
    _ = _ := lintegral_indicator hD E

def polarEnergy52 (ψ : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * actualDot45 ψ ψ (p.2 • polarUnit50 p.1)

/-- Cartesian square-gradient integrability yields Jacobian-weighted
    polar integrability. Measurability is stated explicitly. -/
theorem polar_energy_integrable52 (ψ : ℂ → ℝ)
    (hE : Integrable (actualDot45 ψ ψ) (volume.restrict unitDisk))
    (hm : AEStronglyMeasurable (polarEnergy52 ψ)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1))) :
    IntegrableOn (polarEnergy52 ψ) (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1) := by
  have hrect : MeasurableSet (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpos : ∀ z, 0 ≤ actualDot45 ψ ψ z := fun z =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)] polarEnergy52 ψ := by
    filter_upwards [ae_restrict_mem hrect] with p hp
    exact mul_nonneg hp.2.1.le (hpos _)
  refine ⟨hm,(hasFiniteIntegral_iff_ofReal hn).2 ?_⟩
  have hfin := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpos)).1 hE.2
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal p.2 • ENNReal.ofReal (actualDot45 ψ ψ (p.2 • polarUnit50 p.1)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hrect] with p hp
      unfold polarEnergy52
      change ENNReal.ofReal (p.2 * actualDot45 ψ ψ (p.2 • polarUnit50 p.1)) =
        ENNReal.ofReal p.2 * ENNReal.ofReal (actualDot45 ψ ψ (p.2 • polarUnit50 p.1))
      exact ENNReal.ofReal_mul hp.2.1.le
    _ = ∫⁻ z in unitDisk, ENNReal.ofReal (actualDot45 ψ ψ z) :=
      polar_weighted_mass52 (fun z : ℂ => ENNReal.ofReal (actualDot45 ψ ψ z))
    _ < ⊤ := hfin

/-- Young's inequality for the radial gradient component. -/
theorem radial_pair_bound52 (x y a b : ℝ) (hu : a^2+b^2 = 1) :
    |a*x+b*y| ≤ (1+x^2+y^2)/2 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x+a),sq_nonneg (y+b),sq_nonneg (x-a),sq_nonneg (y-b)]

/-- The singular reference pairing is jointly integrable in polar coordinates
    if the gradient energy is finite and the gradient is bounded in a core. -/
theorem polar_weak_integrable52 (ψ : ℂ → ℝ) (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hE : Integrable (actualDot45 ψ ψ) (volume.restrict unitDisk))
    (hmE : AEStronglyMeasurable (polarEnergy52 ψ)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)))
    (hmW : AEStronglyMeasurable (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)))
    (hcore : ∀ θ r : ℝ, 0 < r → r < δ → actualDot45 ψ ψ (r • polarUnit50 θ) ≤ M) :
    IntegrableOn (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1) := by
  have hrect : MeasurableSet (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hK : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hc0 : IntegrableOn (fun _ : ℝ × ℝ => (1+M)/2)
      (Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1) :=
    ContinuousOn.integrableOn_compact (μ := volume) hK continuous_const.continuousOn
  have hc : IntegrableOn (fun _ : ℝ × ℝ => (1+M)/2)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1) :=
    hc0.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hi := hc.add ((polar_energy_integrable52 ψ hE hmE).const_mul (1/δ))
  apply hi.mono' hmW
  filter_upwards [ae_restrict_mem hrect] with p hp
  let u := polarUnit50 p.1
  let x := gradX44 ψ (p.2 • u)
  let y := gradY44 ψ (p.2 • u)
  have hu : u.re^2+u.im^2 = 1 := by
    have hh := reference_sq_norm49 u
    rw [show ‖u‖ = 1 from polar_unit_norm50 p.1] at hh
    unfold referenceSq48 at hh
    nlinarith only [hh]
  have he : 0 ≤ x*x+y*y := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hb := radial_pair_bound52 x y u.re u.im hu
  change ‖-(u.re*x+u.im*y)‖ ≤ (1+M)/2 + (1/δ)*(p.2*(x*x+y*y))
  rw [Real.norm_eq_abs, abs_neg]
  have hterm : 0 ≤ (1/δ)*(p.2*(x*x+y*y)) :=
    mul_nonneg (div_nonneg zero_le_one hδ.le) (mul_nonneg hp.2.1.le he)
  by_cases hs : p.2 < δ
  · have hsmall := hcore p.1 p.2 hp.2.1 hs
    change x*x+y*y ≤ M at hsmall
    nlinarith only [hb,hsmall,hterm]
  · have hratio : 1 ≤ p.2/δ := (le_div_iff₀ hδ).2 (by simpa using le_of_not_gt hs)
    have hlarge : x*x+y*y ≤ (1/δ)*(p.2*(x*x+y*y)) := by
      calc
        _ = 1*(x*x+y*y) := by ring
        _ ≤ (p.2/δ)*(x*x+y*y) := mul_le_mul_of_nonneg_right hratio he
        _ = _ := by ring
    nlinarith only [hb,hM,hlarge,he]

/-- The radial ACL equation now follows from Cartesian energy and a bounded
    central gradient instead of independently assumed polar integrability. -/
theorem reference_weak_energy52 (ψ : ℂ → ℝ) (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hE : Integrable (actualDot45 ψ ψ) (volume.restrict unitDisk))
    (hmE : AEStronglyMeasurable (polarEnergy52 ψ)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)))
    (hmW : AEStronglyMeasurable (fun p : ℝ × ℝ => polarWeak50 ψ p.swap)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (0 : ℝ) 1)))
    (hcore : ∀ θ r : ℝ, 0 < r → r < δ → actualDot45 ψ ψ (r • polarUnit50 θ) ≤ M)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0)
    (hacl : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      AbsolutelyContinuousOnInterval (fun r : ℝ => ψ (r • polarUnit50 θ)) 0 1)
    (hder : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      HasDerivAt (fun s : ℝ => ψ (s • polarUnit50 θ)) (-polarWeak50 ψ (r,θ)) r) :
    (∫ z, actualDot45 referenceGreen48 ψ z ∂(volume.restrict unitDisk)) =
      (2*Real.pi)*ψ 0 := by
  exact reference_weak_acl51 ψ hb hacl hder (polar_weak_integrable52 ψ δ M hδ hM hE hmE hmW hcore)

#print axioms polar_disk_density52
#print axioms polar_weighted_mass52
#print axioms polar_energy_integrable52
#print axioms radial_pair_bound52
#print axioms polar_weak_integrable52
#print axioms reference_weak_energy52
end BlochFresh
