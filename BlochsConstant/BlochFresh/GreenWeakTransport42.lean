module

public import BlochFresh.GreenIntegrable41

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Cartesian gradient pullback by the actual factor chart. -/
def pullX42 (K : ℂ → ℂ) (x y : ℂ → ℝ) (z : ℂ) : ℝ :=
  (fderiv ℝ K z 1).re*x (K z)+(fderiv ℝ K z 1).im*y (K z)

def pullY42 (K : ℂ → ℂ) (x y : ℂ → ℝ) (z : ℂ) : ℝ :=
  (fderiv ℝ K z Complex.I).re*x (K z)+(fderiv ℝ K z Complex.I).im*y (K z)

/-- The exact area formula and target weak pairing transport the full
    Green equation to the raw tensor. The gradient chain rule and area
    formula are explicit premises, not hidden external axioms. -/
theorem green_transport_pair42 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (g j x y : ℂ → ℝ)
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*(g (K z)*x (K z)+j (K z)*y (K z))
      ∂(volume.restrict unitDisk)) = (∫ z, g z*x z+j z*y z ∂(volume.restrict unitDisk))) :
    (∫ z, tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (pullX42 K g j z) (pullY42 K g j z) (pullX42 K x y z) (pullY42 K x y z)
      ∂(volume.restrict unitDisk)) = (∫ z, g z*x z+j z*y z ∂(volume.restrict unitDisk)) := by
  unfold pullX42 pullY42
  exact (factor_pullback_integral36 h (fun z => g (K z)) (fun z => j (K z))
    (fun z => x (K z)) (fun z => y (K z))).trans harea

/-- Energy of a pulled-back test is the Euclidean target energy, once
    the area identity is supplied for that squared gradient. -/
theorem green_transport_energy42 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (x y : ℂ → ℝ)
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*(x (K z)*x (K z)+y (K z)*y (K z))
      ∂(volume.restrict unitDisk)) = (∫ z, x z*x z+y z*y z ∂(volume.restrict unitDisk))) :
    (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (pullX42 K x y z) (pullY42 K x y z) ∂(volume.restrict unitDisk)) =
      (∫ z, x z*x z+y z*y z ∂(volume.restrict unitDisk)) := by
  have he : ∀ a b c u v : ℝ, tensorEnergy28 a b c u v = tensorMixed28 a b c u v u v := by
    intros
    unfold tensorEnergy28 tensorMixed28
    ring
  simp only [he]
  exact green_transport_pair42 h x y x y harea

/-- Transport the target Green equation and subtract the reference equation
    for the same source test. The mixed and forcing integrability are
    consequences of the already certified energy domination. -/
theorem green_transported_correction42 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (g j x y r s u v : ℂ → ℝ) (R : ℝ)
    (hchain : ∀ᵐ z ∂(volume.restrict unitDisk),
      r z+u z = pullX42 K g j z ∧ s z+v z = pullY42 K g j z)
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*(g (K z)*x (K z)+j (K z)*y (K z))
      ∂(volume.restrict unitDisk)) = (∫ z, g z*x z+j z*y z ∂(volume.restrict unitDisk)))
    (htarget : (∫ z, g z*x z+j z*y z ∂(volume.restrict unitDisk)) = R)
    (href : (∫ z, r z*pullX42 K x y z+s z*pullY42 K x y z ∂(volume.restrict unitDisk)) = R)
    (hN : Integrable (fun z => r z*pullX42 K x y z+s z*pullY42 K x y z) (volume.restrict unitDisk))
    (hE : Integrable (fun z => tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z)) (volume.restrict unitDisk))
    (hD : Integrable (fun z => tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (pullX42 K x y z) (pullY42 K x y z)) (volume.restrict unitDisk))
    (hW : Integrable (fun z => ((greenEntries32 (fderiv ℝ G z)).1+(greenEntries32 (fderiv ℝ G z)).2.2-2)*
      ((r z)^2+(s z)^2)) (volume.restrict unitDisk))
    (hM : AEStronglyMeasurable (fun z => tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (u z) (v z) (pullX42 K x y z) (pullY42 K x y z)) (volume.restrict unitDisk))
    (hF : AEStronglyMeasurable (fun z => tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (r z) (s z) (pullX42 K x y z) (pullY42 K x y z)) (volume.restrict unitDisk)) :
    (∫ z, tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (u z) (v z) (pullX42 K x y z) (pullY42 K x y z) ∂(volume.restrict unitDisk)) =
      -(∫ z, tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (r z) (s z) (pullX42 K x y z) (pullY42 K x y z) ∂(volume.restrict unitDisk)) := by
  let μ := volume.restrict unitDisk
  let a := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).1
  let b := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.1
  let c := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.2
  let X := pullX42 K x y
  let Y := pullY42 K x y
  have ha : ∀ᵐ z ∂μ, 0 < a z := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.1
  have hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1 := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.2
  have hdet : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2 := by
    filter_upwards [hd] with z hz
    rw [hz]
    norm_num
  have hiM := green_mixed_integrable41 μ a b c u v X Y ha hdet hE hD hM
  have hiF := green_forcing_integrable41 μ a b c r s X Y ha hd hW hD hF
  have hp : (∫ z, tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (X z) (Y z) ∂μ) =
      (∫ z, tensorMixed28 (a z) (b z) (c z) (pullX42 K g j z) (pullY42 K g j z) (X z) (Y z) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hchain] with z hz
    rw [hz.1,hz.2]
  have hraw : (∫ z, tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (X z) (Y z) ∂μ) = R :=
    hp.trans ((green_transport_pair42 h g j x y harea).trans htarget)
  exact weak_correction_subtract36 μ a b c r s u v X Y hiM hiF hN hraw href

#print axioms green_transport_pair42
#print axioms green_transport_energy42
#print axioms green_transported_correction42
end BlochFresh
