module

public import BlochFresh.FactorNormalization25

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- The normalized Green comparison integral follows from an almost-everywhere
    remainder inequality. The measure may be the disk area divided by 2π;
    the weight is the squared reference gradient outside the central disk. -/
theorem green_comparison_integral26 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (I q w : α → ℝ) {t k : ℝ}
    (hI : Integrable I μ) (hq : Integrable q μ) (hw : Integrable w μ)
    (h : ∀ᵐ x ∂μ, I x ≤ t*q x+k*w x) :
    (∫ x, I x ∂μ) ≤ t*(∫ x, q x ∂μ)+k*(∫ x, w x ∂μ) := by
  have hq' : Integrable (fun x => t*q x) μ := hq.const_mul t
  have hw' : Integrable (fun x => k*w x) μ := hw.const_mul k
  have hi := integral_mono_ae hI (hq'.add hw') h
  calc
    (∫ x, I x ∂μ) ≤ (∫ x, t*q x+k*w x ∂μ) := hi
    _ = _ := by rw [integral_add hq' hw', integral_const_mul, integral_const_mul]

/-- For the energy density and the mixed term from the weak Green test,
    derive the nonnegative energy and the regular value from the same
    integrals, rather than introducing unrelated scalar witnesses. -/
theorem green_weak_integrals26 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (I E J : α → ℝ) {L : ℝ}
    (hE : ∀ᵐ x ∂μ, 0 ≤ E x)
    (hweak : (∫ x, E x ∂μ) = -(∫ x, J x ∂μ))
    (hvalue : L = -(∫ x, I x ∂μ)-(∫ x, J x ∂μ)) :
    0 ≤ (∫ x, E x ∂μ) ∧ L = -(∫ x, I x ∂μ)+(∫ x, E x ∂μ) := by
  exact ⟨integral_nonneg_of_ae hE, green_identity22 hweak hvalue⟩

/-- The radial integral after polar change of variables for the
    normalized area measure and the reference gradient. -/
theorem annular_radial_integral26 :
    (∫ r : ℝ in (23/100 : ℝ)..1, r⁻¹) = Real.log (100/23) := by
  have h := integral_inv_of_pos (a := (23/100 : ℝ)) (b := (1 : ℝ))
    (by norm_num) (by norm_num)
  rw [show (1 : ℝ)/(23/100) = 100/23 by norm_num] at h
  exact h

/-- Combine the pointwise matrix bound, integrated first variation, actual
    central factor normalization and the two weak tests. The annular weight
    mass, weak equations and global cap remain analytic obligations. -/
theorem upper_from_green_fields26 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (I q w E J : α → ℝ)
    {F H K : ℂ → ℂ} {a b c : ℂ} {R R0 shape : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hR : 0 < R) (hR0 : 0 < R0)
    (hcap : RadiusCap H R) (hAG : 0 < AG) (hAGupper : AG ≤ agHi)
    (hbase : R0 = AG*‖c‖) (hK0 : K 0 = 0)
    (hK : HasDerivAt K b 0) (hHd : HasDerivAt H a 0) (hF : HasDerivAt F c 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z) (hb : b ≠ 0) (hc : c ≠ 0)
    (hI : Integrable I μ) (hq : Integrable q μ) (hw : Integrable w μ)
    (hpoint : ∀ᵐ x ∂μ, I x ≤ t24*q x+((301/100 : ℝ)*t24^2)*w x)
    (hqint : (∫ x, q x ∂μ) ≤ -2022/1000000)
    (hwint : (∫ x, w x ∂μ) ≤ (∫ r : ℝ in (23/100 : ℝ)..1, r⁻¹))
    (hE : ∀ᵐ x ∂μ, 0 ≤ E x)
    (hweak : (∫ x, E x ∂μ) = -(∫ x, J x ∂μ))
    (hvalue : -Real.log ‖b‖ = -(∫ x, I x ∂μ)-(∫ x, J x ∂μ))
    (hshape : shape ≤ (113/100 : ℝ)*t24^2)
    (hgeom : Real.log (R/R0) ≤ shape) : UpperWitness upper24 := by
  have hnorm := central_factor_norm25 hK0 hK hHd hF he hb
  have hN : 0 < ‖a‖ := by
    rw [hnorm]
    exact div_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr hb)
  have hNval : ‖a‖ ≤ ‖deriv H 0‖ := by rw [hHd.deriv]
  have hcmp := green_comparison_integral26 μ I q w hI hq hw hpoint
  have hrem : ((301/100 : ℝ)*t24^2)*(∫ x, w x ∂μ) ≤
      (301/100 : ℝ)*Real.log (100/23)*t24^2 := by
    have hn : 0 ≤ (301/100 : ℝ)*t24^2 := mul_nonneg (by norm_num) (sq_nonneg t24)
    rw [annular_radial_integral26] at hwint
    have h := mul_le_mul_of_nonneg_left hwint hn
    calc
      _ ≤ ((301/100 : ℝ)*t24^2)*Real.log (100/23) := h
      _ = _ := by ring
  have hlog := central_factor_log25 hK0 hK hHd hF he hb hc
  exact central_green_witness24 hH hR hR0 (norm_pos_iff.mpr hc) hN hNval hcap hAG hAGupper
    hbase hqint hrem hshape (integral_nonneg_of_ae hE) hgeom hcmp hweak (hlog.trans hvalue)

#print axioms annular_radial_integral26
#print axioms green_comparison_integral26
#print axioms green_weak_integrals26
#print axioms upper_from_green_fields26
end BlochFresh
