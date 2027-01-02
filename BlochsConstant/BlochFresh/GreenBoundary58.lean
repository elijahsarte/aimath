module

public import BlochFresh.GreenAreaTransport57

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- A disk homeomorphism sends points uniformly near the source boundary
    outside every compact target subdisk. No boundary extension is needed. -/
theorem inverse_boundary_radius58 {K L : ℂ → ℂ}
    (hL : ContinuousOn L unitDisk) (hLm : MapsTo L unitDisk unitDisk)
    (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    ∃ b : ℝ, a ≤ b ∧ b < 1 ∧ ∀ z ∈ unitDisk, b < ‖z‖ → a < ‖K z‖ := by
  have hsub : Metric.closedBall (0 : ℂ) a ⊆ unitDisk := by
    intro w hw
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) ha1)
  have hc := (hL.mono hsub).norm
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall (0 : ℂ) a).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self ha⟩ hc
  have hq : ‖L w‖ < 1 := by
    simpa only [unitDisk,Metric.mem_ball,dist_zero_right] using hLm (hsub hw)
  refine ⟨max a ‖L w‖,le_max_left _ _,max_lt ha1 hq,?_⟩
  intro z hz hb
  by_contra! hsmall
  have hmem : K z ∈ Metric.closedBall (0 : ℂ) a := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hsmall
  have hm : ‖L (K z)‖ ≤ ‖L w‖ := hmax hmem
  rw [hleft z hz] at hm
  exact (not_lt_of_ge (le_trans hm (le_max_right _ _))) hb

/-- On a source or target annulus the logarithmic reference is nonnegative
    and uniformly bounded by minus the logarithm of the inner radius. -/
theorem reference_annulus58 (z : ℂ) (a : ℝ) (ha : 0 < a)
    (hz : z ∈ unitDisk) (hr : a ≤ ‖z‖) :
    0 ≤ referenceGreen48 z ∧ referenceGreen48 z ≤ -(1/2 : ℝ)*Real.log (a^2) := by
  have hn : ‖z‖ < 1 := by
    simpa only [unitDisk,Metric.mem_ball,dist_zero_right] using hz
  have hp : 0 < ‖z‖ := lt_of_lt_of_le ha hr
  have hsq : a^2 ≤ ‖z‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg ha.le hp.le)]
  have hs1 : ‖z‖^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (add_nonneg hp.le (show (0:ℝ) ≤ 1 by norm_num))]
  have hlog := (Real.log_le_log_iff (show 0 < a^2 by positivity) (show 0 < ‖z‖^2 by positivity)).2 hsq
  have hlog1 := (Real.log_le_log_iff (show 0 < ‖z‖^2 by positivity) (show (0:ℝ) < 1 by norm_num)).2 hs1
  rw [Real.log_one] at hlog1
  unfold referenceGreen48
  rw [reference_sq_norm49]
  constructor <;> linarith

/-- Uniform control of the actual Green correction near the source boundary.
    Both logarithms lie in the same interval; their difference costs only
    one copy of the annular bound, not the sum of two bounds. -/
theorem green_boundary_bound58 {K L : ℂ → ℂ}
    (hK : MapsTo K unitDisk unitDisk) (hL : ContinuousOn L unitDisk)
    (hLm : MapsTo L unitDisk unitDisk) (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ b : ℝ, a ≤ b ∧ b < 1 ∧ ∀ z ∈ unitDisk, b < ‖z‖ →
      |correction45 K referenceGreen48 referenceGreen48 z| ≤ -(1/2 : ℝ)*Real.log (a^2) := by
  obtain ⟨b,hab,hb,hout⟩ := inverse_boundary_radius58 hL hLm hleft a ha.le ha1
  refine ⟨b,hab,hb,?_⟩
  intro z hz hnorm
  obtain ⟨h1,h2⟩ := reference_annulus58 z a ha hz (le_trans hab hnorm.le)
  obtain ⟨h3,h4⟩ := reference_annulus58 (K z) a ha (hK hz) (hout z hz hnorm).le
  unfold correction45
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The bound can be made smaller than any positive tolerance. This is
    a uniform scalar boundary limit, not yet a Sobolev trace theorem. -/
theorem green_boundary_zero58 {K L : ℂ → ℂ}
    (hK : MapsTo K unitDisk unitDisk) (hL : ContinuousOn L unitDisk)
    (hLm : MapsTo L unitDisk unitDisk) (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ z ∈ unitDisk, b < ‖z‖ →
      |correction45 K referenceGreen48 referenceGreen48 z| < ε := by
  let a := Real.exp (-ε/2)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    dsimp [a]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨b,hab,hb,hout⟩ := green_boundary_bound58 hK hL hLm hleft a ha ha1
  refine ⟨b,le_trans ha.le hab,hb,?_⟩
  intro z hz hnorm
  have hh := hout z hz hnorm
  have he : Real.log (a^2) = -ε := by
    dsimp [a]
    rw [pow_two,← Real.exp_add,Real.log_exp]
    ring
  rw [he] at hh
  linarith

/-- Both singular reference derivatives exist almost everywhere: a disk
    inverse fixing zero excludes every other point from the pole fiber. -/
theorem reference_nonpole_ae58 {K L : ℂ → ℂ}
    (hL0 : L 0 = 0) (hleft : ∀ z ∈ unitDisk, L (K z) = z) :
    (∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 P (K z)) ∧
    (∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 A z) := by
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have hn : ∀ᵐ z ∂(volume.restrict unitDisk), z ≠ 0 := ae_restrict_of_ae hne
  refine ⟨?_, hn.mono (fun z hz => reference_nonpole55 z hz)⟩
  filter_upwards [hn,ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet unitDisk)] with z hz hzD
  apply reference_nonpole55
  intro hzK
  apply hz
  have he := hleft z hzD
  rw [hzK,hL0] at he
  exact he.symm

theorem green_reference_area58 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hbel : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (ha : NonnegativeArea57 K) (hK : ContinuousOn K unitDisk)
    (ψ : ℂ → ℝ) (hdiff : Differentiable ℝ ψ) (hc : Continuous (fderiv ℝ ψ))
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ψ u = 0)
    (L : ℂ → ℂ) (hL0 : L 0 = 0) (hleft : ∀ z ∈ unitDisk, L (K z) = z)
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
  obtain ⟨hg,hR⟩ := reference_nonpole_ae58 hL0 hleft
  exact green_reference_area57 h hbel hk hk1 ha hK ψ hdiff hc hb hg hR htarget hE href hU hW

#print axioms inverse_boundary_radius58
#print axioms reference_annulus58
#print axioms green_boundary_bound58
#print axioms green_boundary_zero58
#print axioms reference_nonpole_ae58
#print axioms green_reference_area58
end BlochFresh
