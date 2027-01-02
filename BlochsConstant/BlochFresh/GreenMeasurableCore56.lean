module

public import BlochFresh.GreenCore55
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Derivative coordinates are Borel measurable even if the scalar itself
    is not continuous globally. The derivative is Mathlib's actual fderiv. -/
theorem gradX_measurable56 (f : ℂ → ℝ) : Measurable (gradX44 f) :=
  measurable_fderiv_apply_const ℝ f 1

theorem gradY_measurable56 (f : ℂ → ℝ) : Measurable (gradY44 f) :=
  measurable_fderiv_apply_const ℝ f Complex.I

theorem actual_dot_measurable56 (f g : ℂ → ℝ) : Measurable (actualDot45 f g) := by
  unfold actualDot45
  exact ((gradX_measurable56 f).mul (gradX_measurable56 g)).add
    ((gradY_measurable56 f).mul (gradY_measurable56 g))

/-- Measurability of all actual Cartesian derivative entries, including the
    Jacobian and the inverse-matrix tensor, requires no regularity premise. -/
theorem derivative_entries_measurable56 (G : ℂ → ℂ) :
    Measurable (fun z => realJacobian32 (fderiv ℝ G z)) ∧
    Measurable (fun z => (greenEntries32 (fderiv ℝ G z)).1) ∧
    Measurable (fun z => (greenEntries32 (fderiv ℝ G z)).2.1) ∧
    Measurable (fun z => (greenEntries32 (fderiv ℝ G z)).2.2) := by
  have h1 := measurable_fderiv_apply_const ℝ G (1 : ℂ)
  have hi := measurable_fderiv_apply_const ℝ G Complex.I
  have hp := Complex.continuous_re.measurable.comp h1
  have hq := Complex.continuous_re.measurable.comp hi
  have hr := Complex.continuous_im.measurable.comp h1
  have hs := Complex.continuous_im.measurable.comp hi
  have hj := (hp.mul hs).sub (hq.mul hr)
  exact ⟨hj, ((hs.pow_const (2 : ℕ)).add (hq.pow_const (2 : ℕ))).div hj,
    (((hs.mul hr).add (hq.mul hp)).neg).div hj,
    ((hr.pow_const (2 : ℕ)).add (hp.pow_const (2 : ℕ))).div hj⟩

theorem actual_energy_measurable56 (G : ℂ → ℂ) (f : ℂ → ℝ) :
    Measurable (actualEnergy45 G f) := by
  obtain ⟨_,ha,hb,hc⟩ := derivative_entries_measurable56 G
  have hx := gradX_measurable56 f
  have hy := gradY_measurable56 f
  unfold actualEnergy45 tensorEnergy28
  exact ((ha.mul (hx.pow_const (2 : ℕ))).add ((((measurable_const : Measurable (fun _ : ℂ => (2 : ℝ))).mul hb).mul hx).mul hy)).add
    (hc.mul (hy.pow_const (2 : ℕ)))

theorem actual_mixed_measurable56 (G : ℂ → ℂ) (f g : ℂ → ℝ) :
    Measurable (actualMixed45 G f g) := by
  obtain ⟨_,ha,hb,hc⟩ := derivative_entries_measurable56 G
  have hx := gradX_measurable56 f
  have hy := gradY_measurable56 f
  have hu := gradX_measurable56 g
  have hv := gradY_measurable56 g
  unfold actualMixed45 tensorMixed28
  exact (((ha.mul hx).mul hu).add (hb.mul ((hx.mul hv).add (hy.mul hu)))).add
    ((hc.mul hy).mul hv)

theorem actual_forcing_measurable56 (G : ℂ → ℂ) (f g : ℂ → ℝ) :
    Measurable (actualForcing45 G f g) := by
  obtain ⟨_,ha,hb,hc⟩ := derivative_entries_measurable56 G
  have hx := gradX_measurable56 f
  have hy := gradY_measurable56 f
  have hu := gradX_measurable56 g
  have hv := gradY_measurable56 g
  unfold actualForcing45 tensorForcing30 tensorMixed28
  exact ((((ha.sub measurable_const).mul hx).mul hu).add
    (hb.mul ((hx.mul hv).add (hy.mul hu)))).add
    (((hc.sub measurable_const).mul hy).mul hv)

/-- Analyticity of the actual factor chart follows from the undeformed
    analytic central germ, not from an independently imposed chart germ.
    Apply the inverse chain rule at each point of an open neighborhood. -/
theorem factor_analytic_core56 {G H K L : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) (hc : deriv G 0 ≠ 0)
    (hH : DifferentiableOn ℂ H unitDisk)
    (hK : ContinuousOn K unitDisk) (hL : ContinuousOn L unitDisk)
    (hK0 : K 0 = 0) (hL0 : L 0 = 0)
    (hfact : ∀ z ∈ unitDisk, H (K z) = G z)
    (hinv : ∀ z ∈ unitDisk, K (L z) = z) :
    AnalyticAt ℂ K 0 ∧ deriv K 0 ≠ 0 := by
  have hz : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hnb := Metric.isOpen_ball.mem_nhds hz
  have hH0 := hH.analyticAt hnb
  have hK' := (hK 0 hz).continuousAt hnb
  have hL' := (hL 0 hz).continuousAt hnb
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = G z := by
    filter_upwards [hnb] with z hz'
    exact hfact z hz'
  have hi : ∀ᶠ z in 𝓝 (0 : ℂ), K (L z) = z := by
    filter_upwards [hnb] with z hz'
    exact hinv z hz'
  obtain ⟨hreg,hder⟩ := factor_derivative30 hG.hasStrictDerivAt hc hH0 hK0 hK' hL0 hL' he hi
  have hnonzero : ∀ᶠ w in 𝓝 (0 : ℂ), deriv H w ≠ 0 := by
    have hh : ({0}ᶜ : Set ℂ) ∈ 𝓝 (deriv H 0) :=
      isOpen_compl_singleton.mem_nhds (by simpa using hreg)
    exact hH0.deriv.continuousAt.eventually hh
  have ht : Tendsto K (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hk : Tendsto K (𝓝 (0 : ℂ)) (𝓝 (K 0)) := hK'
    simpa only [hK0] using hk
  have hlocal : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ K z := by
    filter_upwards [hnb,hG.eventually_analyticAt,ht.eventually hH0.eventually_analyticAt,
      ht.eventually hnonzero] with z hz' hg hh hn
    have hnb' := Metric.isOpen_ball.mem_nhds hz'
    have hfact' : H ∘ K =ᶠ[𝓝 z] G := by
      filter_upwards [hnb'] with w hw
      exact hfact w hw
    exact (HasDerivAt.of_comp_left ((hK z hz').continuousAt hnb')
      hh.hasStrictDerivAt.hasDerivAt hg.hasStrictDerivAt.hasDerivAt hn hfact').differentiableAt
  have hOn : DifferentiableOn ℂ K {z | DifferentiableAt ℂ K z} := by
    intro z hz'
    exact hz'.differentiableWithinAt
  refine ⟨hOn.analyticAt hlocal,?_⟩
  rw [hder.deriv]
  exact mul_ne_zero (inv_ne_zero hreg) hc

/-- The preceding regularity and measurable derivative results discharge
    both the separate analytic-chart and measurable-energy assumptions. -/
theorem green_factor_core_energy56 {G H K L : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1)
    (hG : AnalyticAt ℂ G 0) (hc : deriv G 0 ≠ 0)
    (hH : DifferentiableOn ℂ H unitDisk)
    (hK : ContinuousOn K unitDisk) (hL : ContinuousOn L unitDisk)
    (hK0 : K 0 = 0) (hL0 : L 0 = 0)
    (hfact : ∀ z ∈ unitDisk, H (K z) = G z)
    (hleft : ∀ z ∈ unitDisk, L (K z) = z)
    (hright : ∀ z ∈ unitDisk, K (L z) = z)
    (hJ : Integrable (fun z => realJacobian32 (fderiv ℝ K z)) (volume.restrict unitDisk)) :
    Integrable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48))
      (volume.restrict unitDisk) := by
  obtain ⟨ha,hn⟩ := factor_analytic_core56 hG hc hH hK hL hK0 hL0 hfact hright
  have hz : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hL' := (hL 0 hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)
  exact green_core_energy55 h hb hk hk1 ha hK0 hn hL' hL0 hleft hJ
    (actual_energy_measurable56 G _).aestronglyMeasurable

/-- The polar coordinate pullbacks of the actual energy and singular
    pairing are measurable without any extra radial regularity assumption. -/
theorem polar_fields_measurable56 (ψ : ℂ → ℝ) :
    Measurable (polarEnergy52 ψ) ∧
    Measurable (fun p : ℝ × ℝ => polarWeak50 ψ p.swap) := by
  have hu : Continuous polarUnit50 := by unfold polarUnit50; fun_prop
  have hunit : Continuous (fun p : ℝ × ℝ => polarUnit50 p.1) :=
    hu.comp continuous_fst
  have harg : Continuous (fun p : ℝ × ℝ => p.2 • polarUnit50 p.1) :=
    continuous_snd.smul hunit
  have hx := (gradX_measurable56 ψ).comp harg.measurable
  have hy := (gradY_measurable56 ψ).comp harg.measurable
  have hr : Measurable (fun p : ℝ × ℝ => (polarUnit50 p.1).re) :=
    (Complex.continuous_re.comp hunit).measurable
  have hi : Measurable (fun p : ℝ × ℝ => (polarUnit50 p.1).im) :=
    (Complex.continuous_im.comp hunit).measurable
  constructor
  · exact measurable_snd.mul ((actual_dot_measurable56 ψ ψ).comp harg.measurable)
  · exact ((hr.mul hx).add (hi.mul hy)).neg

/-- Obtain the polar and Cartesian integrable pairings directly from the
    square gradient and core bound. -/
theorem reference_pair_energy56 (ψ : ℂ → ℝ) (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hE : Integrable (actualDot45 ψ ψ) (volume.restrict unitDisk))
    (hcore : ∀ θ r : ℝ, 0 < r → r < δ → actualDot45 ψ ψ (r • polarUnit50 θ) ≤ M) :
    Integrable (actualDot45 referenceGreen48 ψ) (volume.restrict unitDisk) := by
  obtain ⟨he,hw⟩ := polar_fields_measurable56 ψ
  exact reference_pair_integrable53 ψ (actual_dot_measurable56 referenceGreen48 ψ).aestronglyMeasurable
    (polar_weak_integrable52 ψ δ M hδ hM hE he.aestronglyMeasurable hw.aestronglyMeasurable hcore)

#print axioms polar_fields_measurable56
#print axioms reference_pair_energy56
#print axioms gradX_measurable56
#print axioms gradY_measurable56
#print axioms actual_dot_measurable56
#print axioms derivative_entries_measurable56
#print axioms actual_energy_measurable56
#print axioms actual_mixed_measurable56
#print axioms actual_forcing_measurable56
#print axioms factor_analytic_core56
#print axioms green_factor_core_energy56
end BlochFresh
