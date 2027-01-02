module

public import BlochFresh.GreenGradientChain43

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BlochFresh

def gradX44 (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z 1

def gradY44 (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z Complex.I

/-- Transport the actual derivatives of both scalar compositions, without
    independently supplied Cartesian pullback fields. -/
theorem green_actual_pair44 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (g ψ : ℂ → ℝ)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt g P (K z))
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z))
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*
      (gradX44 g (K z)*gradX44 ψ (K z)+gradY44 g (K z)*gradY44 ψ (K z))
      ∂(volume.restrict unitDisk)) =
      (∫ z, gradX44 g z*gradX44 ψ z+gradY44 g z*gradY44 ψ z ∂(volume.restrict unitDisk))) :
    (∫ z, tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (gradX44 (fun w => g (K w)) z) (gradY44 (fun w => g (K w)) z)
      (gradX44 (fun w => ψ (K w)) z) (gradY44 (fun w => ψ (K w)) z)
      ∂(volume.restrict unitDisk)) =
      (∫ z, gradX44 g z*gradX44 ψ z+gradY44 g z*gradY44 ψ z ∂(volume.restrict unitDisk)) := by
  calc
    _ = (∫ z, tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (pullX42 K (gradX44 g) (gradY44 g) z) (pullY42 K (gradX44 g) (gradY44 g) z)
      (pullX42 K (gradX44 ψ) (gradY44 ψ) z) (pullY42 K (gradX44 ψ) (gradY44 ψ) z)
      ∂(volume.restrict unitDisk)) := by
        apply integral_congr_ae
        filter_upwards [factor_gradient_chain43 h g hg,factor_gradient_chain43 h ψ hψ] with z hz hw
        change gradX44 (fun w => g (K w)) z = pullX42 K (gradX44 g) (gradY44 g) z ∧
          gradY44 (fun w => g (K w)) z = pullY42 K (gradX44 g) (gradY44 g) z at hz
        change gradX44 (fun w => ψ (K w)) z = pullX42 K (gradX44 ψ) (gradY44 ψ) z ∧
          gradY44 (fun w => ψ (K w)) z = pullY42 K (gradX44 ψ) (gradY44 ψ) z at hw
        rw [hz.1,hz.2,hw.1,hw.2]
    _ = _ := green_transport_pair42 h (gradX44 g) (gradY44 g) (gradX44 ψ) (gradY44 ψ) harea

/-- Energy identity for the actual composed scalar, at a.e. differentiability
    points, with the area formula still an explicit premise. -/
theorem green_actual_energy44 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ψ : ℂ → ℝ)
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z))
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*
      (gradX44 ψ (K z)*gradX44 ψ (K z)+gradY44 ψ (K z)*gradY44 ψ (K z))
      ∂(volume.restrict unitDisk)) =
      (∫ z, gradX44 ψ z*gradX44 ψ z+gradY44 ψ z*gradY44 ψ z ∂(volume.restrict unitDisk))) :
    (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
      (gradX44 (fun w => ψ (K w)) z) (gradY44 (fun w => ψ (K w)) z)
      ∂(volume.restrict unitDisk)) =
      (∫ z, gradX44 ψ z*gradX44 ψ z+gradY44 ψ z*gradY44 ψ z ∂(volume.restrict unitDisk)) := by
  have he : ∀ a b c u v : ℝ, tensorEnergy28 a b c u v = tensorMixed28 a b c u v u v := by
    intros
    unfold tensorEnergy28 tensorMixed28
    ring
  simp only [he]
  exact green_actual_pair44 h ψ ψ hψ hψ harea

/-- The actual correction-gradient premise needed by the transported weak
    equation follows from a.e. local scalar identities and derivatives. -/
theorem green_actual_split44 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (g R U : ℂ → ℝ)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt g P (K z))
    (hRU : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A B : ℂ →L[ℝ] ℝ,
      HasFDerivAt R A z ∧ HasFDerivAt U B z ∧
      (fun w => R w + U w) =ᶠ[𝓝 z] (fun w => g (K w))) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      gradX44 R z+gradX44 U z = pullX42 K (gradX44 g) (gradY44 g) z ∧
      gradY44 R z+gradY44 U z = pullY42 K (gradX44 g) (gradY44 g) z := by
  filter_upwards [h,hg,hRU] with z hz hp hr
  obtain ⟨D,_,hD,_,_,_,_,_⟩ := hz
  obtain ⟨P,hP⟩ := hp
  obtain ⟨A,B,hA,hB,he⟩ := hr
  unfold gradX44 gradY44
  rw [hA.fderiv,hB.fderiv]
  exact green_correction_chain43 D P A B hD hP hA hB he

#print axioms green_actual_pair44
#print axioms green_actual_energy44
#print axioms green_actual_split44
end BlochFresh
