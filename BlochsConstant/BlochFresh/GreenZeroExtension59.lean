module

public import BlochFresh.GreenBoundary58
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Filling the removable pole and extending by zero outside the disk. -/
def greenZeroExtension59 (K : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z = 0 then c else if z ∈ unitDisk then
    correction45 K referenceGreen48 referenceGreen48 z else 0

theorem green_extension_eq59 (K : ℂ → ℂ) (c : ℝ) {z : ℂ}
    (hz : z ∈ unitDisk) (hn : z ≠ 0) :
    greenZeroExtension59 K c =ᶠ[𝓝 z] correction45 K referenceGreen48 referenceGreen48 := by
  have hne : ({0}ᶜ : Set ℂ) ∈ 𝓝 z :=
    isOpen_compl_singleton.mem_nhds (by simpa using hn)
  filter_upwards [hne, Metric.isOpen_ball.mem_nhds hz] with w hw hwD
  have hwne : w ≠ 0 := by simpa using hw
  simp [greenZeroExtension59,hwne,hwD]

/-- The a.e. actual Cartesian derivative is unchanged by filling the pole. -/
theorem green_extension_gradient59 (K : ℂ → ℂ) (c : ℝ) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      fderiv ℝ (greenZeroExtension59 K c) z =
      fderiv ℝ (correction45 K referenceGreen48 referenceGreen48) z := by
  have hn : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hn,
    ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet unitDisk)] with z hz hzD
  exact (green_extension_eq59 K c hzD hz).fderiv_eq

/-- Uniform boundary convergence suffices for continuity of the zero
    extension at every point outside the open disk. -/
theorem green_extension_outer59 {K L : ℂ → ℂ} (c : ℝ)
    (hK : MapsTo K unitDisk unitDisk) (hL : ContinuousOn L unitDisk)
    (hLm : MapsTo L unitDisk unitDisk) (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    {z : ℂ} (hz : z ∉ unitDisk) : ContinuousAt (greenZeroExtension59 K c) z := by
  have hz1 : 1 ≤ ‖z‖ := by
    simpa only [unitDisk,Metric.mem_ball,dist_zero_right,not_lt] using hz
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,norm_zero] at hz1
    norm_num at hz1
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨b,hb0,hb,hout⟩ := green_boundary_zero58 hK hL hLm hleft ε hε
  have hop : IsOpen {w : ℂ | b < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hmem : z ∈ {w : ℂ | b < ‖w‖} := lt_of_lt_of_le hb hz1
  obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hmem)
  refine ⟨d,hd,?_⟩
  intro w hw
  have hwlarge : b < ‖w‖ := hdsub (Metric.mem_ball.mpr hw)
  have hw0 : w ≠ 0 := by
    intro he
    rw [he,norm_zero] at hwlarge
    linarith
  by_cases hwD : w ∈ unitDisk
  · simpa [greenZeroExtension59,hz0,hz,hw0,hwD,Real.dist_eq] using hout w hwD hwlarge
  · simp [greenZeroExtension59,hz0,hz,hw0,hwD,hε]

/-- The continuous extension has a regular germ at zero, equals the old
    correction off the pole, and vanishes outside the disk. -/
theorem green_extension_continuous59 {K L : ℂ → ℂ}
    (hKc : ContinuousOn K unitDisk) (hK : MapsTo K unitDisk unitDisk)
    (hL : ContinuousOn L unitDisk) (hLm : MapsTo L unitDisk unitDisk)
    (hL0 : L 0 = 0) (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    (hKa : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hreg : deriv K 0 ≠ 0) :
    ∃ c : ℝ, Continuous (greenZeroExtension59 K c) := by
  obtain ⟨Q,hQ,hq,he⟩ := core_quotient55 hKa hK0 hreg
  let S : ℂ → ℝ := fun w => referenceGreen48 (Q w)
  refine ⟨S 0,continuous_iff_continuousAt.mpr ?_⟩
  intro z
  by_cases hz : z ∈ unitDisk
  · by_cases hn : z = 0
    · subst z
      have hQevent : ∀ᶠ w in 𝓝 (0 : ℂ), Q w ≠ 0 := by
        have hne : ({0}ᶜ : Set ℂ) ∈ 𝓝 (Q 0) :=
          isOpen_compl_singleton.mem_nhds (by simpa using hq)
        exact hQ.continuousAt.eventually hne
      have hEq : greenZeroExtension59 K (S 0) =ᶠ[𝓝 (0 : ℂ)] S := by
        filter_upwards [hQevent,Metric.isOpen_ball.mem_nhds hz] with w hw hwD
        by_cases hw0 : w = 0
        · simp [greenZeroExtension59,hw0]
        · rw [greenZeroExtension59,ite_eq_right hw0,ite_eq_left hwD]
          exact core_log_cancel55 K Q w hw0 hw (he w)
      exact (continuousAt_congr hEq).2 (core_extension_smooth55 hQ hq).continuousAt
    · have hk0 : K z ≠ 0 := by
        intro hk
        apply hn
        have hv := hleft z hz
        rw [hk,hL0] at hv
        exact hv.symm
      obtain ⟨P,hP⟩ := reference_nonpole55 (K z) hk0
      obtain ⟨A,hA⟩ := reference_nonpole55 z hn
      have hcK : ContinuousAt K z := (hKc z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hU : ContinuousAt (correction45 K referenceGreen48 referenceGreen48) z :=
        (hP.continuousAt.comp hcK).sub hA.continuousAt
      exact (continuousAt_congr (green_extension_eq59 K (S 0) hz hn)).2 hU
  · exact green_extension_outer59 (S 0) hK hL hLm hleft hz

/-- The zero extension is supported in the closed unit disk. -/
theorem green_extension_compact59 (K : ℂ → ℂ) (c : ℝ) :
    HasCompactSupport (greenZeroExtension59 K c) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
  intro z hz
  have hzD : z ∉ unitDisk := by
    intro hz'
    apply hz
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz').le
  have hz0 : z ≠ 0 := by
    intro he
    apply hz
    rw [he]
    exact Metric.mem_closedBall_self (by norm_num)
  simp [greenZeroExtension59,hz0,hzD]

/-- The regularized continuous correction has finite scalar L² mass on
    the entire plane; identification of its weak gradient is separate. -/
theorem green_extension_square59 (K : ℂ → ℂ) (c : ℝ)
    (hc : Continuous (greenZeroExtension59 K c)) :
    Integrable (fun z => (greenZeroExtension59 K c z)^2) volume := by
  have hs : HasCompactSupport (fun z => (greenZeroExtension59 K c z)^2) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
    intro z hz
    have hzD : z ∉ unitDisk := by
      intro hz'
      apply hz
      exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz').le
    have hz0 : z ≠ 0 := by
      intro he
      apply hz
      rw [he]
      exact Metric.mem_closedBall_self (by norm_num)
    simp [greenZeroExtension59,hz0,hzD]
  exact (hc.pow 2).integrable_of_hasCompactSupport hs

#print axioms green_extension_square59
#print axioms green_extension_compact59
#print axioms green_extension_eq59
#print axioms green_extension_gradient59
#print axioms green_extension_outer59
#print axioms green_extension_continuous59
end BlochFresh
