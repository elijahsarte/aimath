module

public import BlochFresh.GreenSupportedEnergy46

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Vanishing antilinear derivative is exactly the Cartesian conformal
    condition, and hence gives the identity tensor. -/
theorem green_zero_antilinear47 (D : ℂ →L[ℝ] ℂ)
    (hd : 0 < realJacobian32 D) (h : D 1+Complex.I*D Complex.I = 0) :
    greenEntries32 D = (1,0,1) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.zero_re,Complex.zero_im,zero_mul,one_mul,
    zero_sub,zero_add] at hr hi
  exact green_conformal37 D hd (by linarith only [hi]) (by linarith only [hr])

/-- On the actual deformation, zero antilinear derivative forces the
    actual tensor to be the identity, including on a conformal core. -/
theorem green_factor_zero_support47 {G H K : ℂ → ℂ}
    (h : FactorDerivativeData32 G H K) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      (fderiv ℝ G z) 1+Complex.I*(fderiv ℝ G z) Complex.I = 0 →
      greenEntries32 (fderiv ℝ G z) = (1,0,1) := by
  filter_upwards [h] with z hz
  obtain ⟨D,E,_,hE,hd,hc,h1,hi⟩ := hz
  rw [hE.fderiv]
  intro hz
  have hdet : realJacobian32 E = (deriv H (K z)).re^2*realJacobian32 D+
      (deriv H (K z)).im^2*realJacobian32 D := by
    unfold realJacobian32
    rw [h1,hi]
    simp only [Complex.mul_re,Complex.mul_im]
    ring
  have hpos : 0 < realJacobian32 E := by
    rw [hdet,← add_mul]
    exact mul_pos hc hd
  exact green_zero_antilinear47 E hpos hz

/-- Actual forcing vanishes identically at such points, for any scalar
    reference and test (regardless of the reference gradient size). -/
theorem green_actual_forcing_support47 {G H K : ℂ → ℂ}
    (h : FactorDerivativeData32 G H K) (R ψ : ℂ → ℝ) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      (fderiv ℝ G z) 1+Complex.I*(fderiv ℝ G z) Complex.I = 0 →
      actualForcing45 G R ψ z = 0 := by
  filter_upwards [green_factor_zero_support47 h] with z hz
  intro ha
  unfold actualForcing45
  rw [hz ha]
  unfold tensorForcing30 tensorMixed28
  ring

/-- The localized reference energy bound now follows directly from the
    raw derivative support condition, rather than a separate tensor
    support hypothesis. L is any integrable squared gradient agreeing
    with the reference where the raw antilinear derivative is nonzero. -/
theorem green_factor_supported_weight47 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (R : ℂ → ℝ) (L : ℂ → ℝ)
    (hL : Integrable L (volume.restrict unitDisk))
    (hLn : ∀ᵐ z ∂(volume.restrict unitDisk), 0 ≤ L z)
    (hs : ∀ᵐ z ∂(volume.restrict unitDisk),
      (fderiv ℝ G z) 1+Complex.I*(fderiv ℝ G z) Complex.I = 0 ∨
        (gradX44 R z)^2+(gradY44 R z)^2 = L z)
    (hm : AEStronglyMeasurable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*((gradX44 R z)^2+(gradY44 R z)^2))
      (volume.restrict unitDisk)) :
    Integrable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*((gradX44 R z)^2+(gradY44 R z)^2))
      (volume.restrict unitDisk) ∧
    (∫ z, ((greenEntries32 (fderiv ℝ G z)).1+
      (greenEntries32 (fderiv ℝ G z)).2.2-2)*((gradX44 R z)^2+(gradY44 R z)^2)
      ∂(volume.restrict unitDisk)) ≤ (4*k^2/(1-k^2))*(∫ z, L z ∂(volume.restrict unitDisk)) := by
  let μ := volume.restrict unitDisk
  let a := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).1
  let b := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.1
  let c := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.2
  let N := fun z : ℂ => (gradX44 R z)^2+(gradY44 R z)^2
  have ha : ∀ᵐ z ∂μ, 0 < a z := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.1
  have hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1 := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.2
  have ht : ∀ᵐ z ∂μ, a z+c z-2 ≤ 4*k^2/(1-k^2) := by
    filter_upwards [factor_green_trace33 h hb hk hk1] with z hz
    exact green_trace_excess35 (a z) (c z) k hk hk1 hz
  have hN : ∀ᵐ z ∂μ, 0 ≤ N z := by
    filter_upwards with z
    dsimp [N]
    positivity
  have hsup : ∀ᵐ z ∂μ, a z+c z-2 = 0 ∨ N z = L z := by
    filter_upwards [hs,green_factor_zero_support47 h] with z hz hc
    rcases hz with hz|hz
    · left
      change (greenEntries32 (fderiv ℝ G z)).1+(greenEntries32 (fderiv ℝ G z)).2.2-2 = 0
      rw [hc hz]
      norm_num
    · exact Or.inr hz
  have hp : 0 < 1-k^2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith)]
  have hM : 0 ≤ 4*k^2/(1-k^2) := div_nonneg (by positivity) hp.le
  exact green_supported_weight46 μ a b c N L _ ha hd ht hN hL hsup hLn hM hm

#print axioms green_zero_antilinear47
#print axioms green_factor_zero_support47
#print axioms green_actual_forcing_support47
#print axioms green_factor_supported_weight47
end BlochFresh
