module

public import BlochFresh.GreenCorrectionEnergy54
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Continuity of the inverse at zero yields uniform separation from the
    target pole outside every positive source radius, even near the boundary. -/
theorem inverse_radius_separation55 {K L : ℂ → ℂ} (hL : ContinuousAt L 0)
    (hL0 : L 0 = 0) (hinv : ∀ z ∈ unitDisk, L (K z) = z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ unitDisk, δ^2 ≤ referenceSq48 z →
      ε^2 ≤ referenceSq48 (K z) := by
  obtain ⟨ε,hε,hc⟩ := Metric.continuousAt_iff.mp hL δ hδ
  refine ⟨ε,hε,?_⟩
  intro z hz hs
  rw [reference_sq_norm49] at hs ⊢
  by_contra! ht
  have ht' : ‖K z‖ < ε := by
    by_contra! hn
    nlinarith [norm_nonneg (K z), mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (norm_nonneg (K z)) hε.le)]
  have h := hc (x := K z) (by simpa only [dist_zero_right] using ht')
  rw [hinv z hz,hL0,dist_zero_right] at h
  have hsum : 0 < ‖z‖ + δ := by linarith [norm_nonneg z]
  nlinarith [mul_pos (sub_pos.mpr h) hsum]

/-- The analytic divided difference removes the central zero exactly. -/
theorem core_quotient55 {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (hzero : K 0 = 0) (hreg : deriv K 0 ≠ 0) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧ (∀ z : ℂ, K z = z*Q z) := by
  refine ⟨dslope K 0,hK.dslope 0,?_,?_⟩
  · simpa only [dslope_same] using hreg
  · intro z
    have h := sub_smul_dslope_of_zero hzero z
    simpa only [sub_zero,smul_eq_mul] using h.symm

/-- Pointwise cancellation of the pole in the actual scalar correction. -/
theorem core_log_cancel55 (K Q : ℂ → ℂ) (z : ℂ)
    (hz : z ≠ 0) (hq : Q z ≠ 0) (he : K z = z*Q z) :
    correction45 K referenceGreen48 referenceGreen48 z = referenceGreen48 (Q z) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hm : ‖Q z‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  unfold correction45 referenceGreen48
  rw [he,reference_sq_norm49 (z*Q z),reference_sq_norm49 z,reference_sq_norm49 (Q z),norm_mul,mul_pow,
    Real.log_mul (pow_ne_zero 2 hn) (pow_ne_zero 2 hm)]
  ring

/-- Away from zero the scalar cancellation also identifies the actual
    Fréchet derivative, provided the regular extension is differentiable. -/
theorem core_log_gradient55 {K Q : ℂ → ℂ} {z : ℂ} {D : ℂ →L[ℝ] ℝ}
    (he : ∀ w : ℂ, K w = w*Q w)
    (hn : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ Q w ≠ 0)
    (hd : HasFDerivAt (fun w => referenceGreen48 (Q w)) D z) :
    HasFDerivAt (correction45 K referenceGreen48 referenceGreen48) D z := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [hn] with w hw
  exact core_log_cancel55 K Q w hw.1 hw.2 (he w)

/-- The reference scalar has an actual real derivative at every non-pole. -/
theorem reference_nonpole55 (z : ℂ) (hz : z ≠ 0) :
    ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 D z := by
  have hq : referenceSq48 z ≠ 0 := by
    rw [reference_sq_norm49]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hr : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hs := (hr.fun_mul hr).add (hi.fun_mul hi)
  change HasFDerivAt referenceSq48 _ z at hs
  have hl := (hs.log hq).const_mul (-1/2 : ℝ)
  exact ⟨_,hl⟩

/-- The regular extension has a continuous actual derivative at the pole.
    It is a different scalar at zero; no equality at the pole is asserted. -/
theorem core_extension_smooth55 {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q 0) (hq : Q 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun w => referenceGreen48 (Q w)) 0 := by
  have hqr : AnalyticAt ℝ Q 0 := hQ.restrictScalars
  have hq1 : ContDiffAt ℝ 1 Q 0 := hqr.contDiffAt
  have hr : ContDiffAt ℝ 1 (fun w : ℂ => (Q w).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 hq1
  have hi : ContDiffAt ℝ 1 (fun w : ℂ => (Q w).im) 0 :=
    Complex.imCLM.contDiff.contDiffAt.comp 0 hq1
  have hs : ContDiffAt ℝ 1 (fun w => referenceSq48 (Q w)) 0 :=
    (hr.mul hr).add (hi.mul hi)
  have hn : referenceSq48 (Q 0) ≠ 0 := by
    rw [reference_sq_norm49]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  unfold referenceGreen48
  exact contDiffAt_const.mul (hs.log hn)

/-- The analytic regular extension has uniformly bounded actual gradient
    on a punctured core, where it equals the original Green correction. -/
theorem core_gradient_bound55 {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (hzero : K 0 = 0) (hreg : deriv K 0 ≠ 0) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ →
      actualDot45 (correction45 K referenceGreen48 referenceGreen48)
        (correction45 K referenceGreen48 referenceGreen48) z ≤ M := by
  obtain ⟨Q,hQ,hq,he⟩ := core_quotient55 hK hzero hreg
  let S : ℂ → ℝ := fun w => referenceGreen48 (Q w)
  have hS : ContDiffAt ℝ 1 S 0 := core_extension_smooth55 hQ hq
  have hD : ContinuousAt (fderiv ℝ S) 0 :=
    (hS.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hx : ContinuousAt (gradX44 S) 0 := hD.clm_apply continuousAt_const
  have hy : ContinuousAt (gradY44 S) 0 := hD.clm_apply continuousAt_const
  have hE : ContinuousAt (actualDot45 S S) 0 := (hx.mul hx).add (hy.mul hy)
  obtain ⟨d,hd,hbound⟩ := Metric.continuousAt_iff.mp hE 1 zero_lt_one
  have hQevent : ∀ᶠ w in 𝓝 (0 : ℂ), Q w ≠ 0 := by
    have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 (Q 0) :=
      isOpen_compl_singleton.mem_nhds (by simpa using hq)
    exact hQ.continuousAt.eventually hn
  obtain ⟨e,hepos,hball⟩ := Metric.mem_nhds_iff.mp hQevent
  refine ⟨min d e, actualDot45 S S 0+1, lt_min hd hepos, ?_, ?_⟩
  · unfold actualDot45
    nlinarith [sq_nonneg (gradX44 S 0),sq_nonneg (gradY44 S 0)]
  · intro z hz hzsmall
    have hzD : ‖z‖ < d := lt_of_lt_of_le hzsmall (min_le_left _ _)
    have hzE : z ∈ Metric.ball (0 : ℂ) e := by
      simpa only [Metric.mem_ball,dist_zero_right] using lt_of_lt_of_le hzsmall (min_le_right d e)
    have hne : ({0}ᶜ : Set ℂ) ∈ 𝓝 z :=
      isOpen_compl_singleton.mem_nhds (by simpa using hz)
    have heq : correction45 K referenceGreen48 referenceGreen48 =ᶠ[𝓝 z] S := by
      filter_upwards [hne, Metric.isOpen_ball.mem_nhds hzE] with w hw hwE
      exact core_log_cancel55 K Q w (by simpa using hw) (hball hwE) (he w)
    have hf : fderiv ℝ (correction45 K referenceGreen48 referenceGreen48) z =
        fderiv ℝ S z := heq.fderiv_eq
    have henergy : actualDot45 (correction45 K referenceGreen48 referenceGreen48)
        (correction45 K referenceGreen48 referenceGreen48) z = actualDot45 S S z := by
      unfold actualDot45 gradX44 gradY44
      rw [hf]
    rw [henergy]
    have hb := hbound (x := z) (by simpa only [dist_zero_right] using hzD)
    rw [Real.dist_eq] at hb
    linarith only [(abs_lt.mp hb).2]

/-- For a disk factor with analytic regular core, finite Jacobian mass
    suffices for correction energy, together with actual measurability and
    the already established tensor/distortion data. -/
theorem green_core_energy55 {G H K L : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1)
    (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hreg : deriv K 0 ≠ 0)
    (hL : ContinuousAt L 0) (hL0 : L 0 = 0)
    (hinv : ∀ z ∈ unitDisk, L (K z) = z)
    (hJ : Integrable (fun z => realJacobian32 (fderiv ℝ K z)) (volume.restrict unitDisk))
    (hm : AEStronglyMeasurable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48))
      (volume.restrict unitDisk)) :
    Integrable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48))
      (volume.restrict unitDisk) := by
  obtain ⟨δ,M,hδ,hM,hcore⟩ := core_gradient_bound55 hK hK0 hreg
  obtain ⟨ε,hε,hsep⟩ := inverse_radius_separation55 hL hL0 hinv δ hδ
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have hn : ∀ᵐ z ∂(volume.restrict unitDisk), z ≠ 0 := ae_restrict_of_ae hne
  have hR : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 A z :=
    hn.mono (fun z hz => reference_nonpole55 z hz)
  have hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 P (K z) := by
    filter_upwards [hn,ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet unitDisk)] with z hz hzD
    apply reference_nonpole55
    intro hzK
    apply hz
    have he := hinv z hzD
    rw [hzK,hL0] at he
    exact he.symm
  apply green_correction_energy54 h hb hk hk1 hδ hε hM hg hR hJ _ hm
  filter_upwards [hn,ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet unitDisk)] with z hz hzD
  by_cases hs : ‖z‖ < δ
  · exact Or.inl (hcore z hz hs)
  · have hs' : δ^2 ≤ referenceSq48 z := by
      rw [reference_sq_norm49]
      have hle := le_of_not_gt hs
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hδ.le (norm_nonneg z))]
    exact Or.inr ⟨hs',hsep z hzD hs'⟩

#print axioms green_core_energy55
#print axioms core_extension_smooth55
#print axioms core_gradient_bound55
#print axioms inverse_radius_separation55
#print axioms core_quotient55
#print axioms core_log_cancel55
#print axioms core_log_gradient55
#print axioms reference_nonpole55
end BlochFresh
