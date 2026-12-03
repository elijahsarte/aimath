module

public import BlochFresh.GreenPullback36

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- The self-energy is bounded by the actual weighted forcing density.
    No global square integrability of the singular reference gradient is required. -/
theorem green_self_weighted37 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z)
    (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (hw : (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) =
      -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ)) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ) := by
  let E := fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)
  let F := fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)
  let W := fun z => (a z+c z-2)*((r z)^2+(s z)^2)
  have hE' : Integrable E μ := hE
  have hF' : Integrable (fun z => (2 : ℝ)*F z) μ := hF.const_mul 2
  have hW' : Integrable W μ := hW
  have hp : ∀ᵐ z ∂μ, 0 ≤ E z+2*F z+W z := by
    filter_upwards [ha,hd] with z hza hzd
    exact green_forcing_completion35 (a z) (b z) (c z) (r z) (s z) (u z) (v z) hza hzd
  have h := integral_nonneg_of_ae hp
  have hadd : (∫ z, E z+2*F z+W z ∂μ) =
      (∫ z, E z+2*F z ∂μ)+(∫ z, W z ∂μ) := integral_add (hE'.add hF') hW'
  have hsum : (∫ z, E z+2*F z ∂μ) =
      (∫ z, E z ∂μ)+(∫ z, 2*F z ∂μ) := integral_add hE' hF'
  have hf : (∫ z, 2*F z ∂μ) = 2*(∫ z, F z ∂μ) := by rw [integral_const_mul]
  rw [hadd,hsum,hf] at h
  change (∫ z, E z ∂μ) = -(∫ z, F z ∂μ) at hw
  change (∫ z, E z ∂μ) ≤ (∫ z, W z ∂μ)
  linarith

/-- The reference field may be replaced by any field agreeing with it
    wherever the Green tensor is not the identity. -/
theorem green_local_forcing37 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s rx sy u v : α → ℝ)
    (hs : ∀ᵐ z ∂μ, (a z = 1 ∧ b z = 0 ∧ c z = 1) ∨ (r z = rx z ∧ s z = sy z)) :
    (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ) =
      (∫ z, tensorForcing30 (a z) (b z) (c z) (rx z) (sy z) (u z) (v z) ∂μ) := by
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  rcases hz with ⟨ha,hb,hc⟩ | ⟨hr,hs'⟩
  · rw [ha,hb,hc]
    unfold tensorForcing30 tensorMixed28
    ring
  · rw [hr,hs']

/-- A weak self-test using the original singular field gives the energy
    estimate using only its square-integrable localization. -/
theorem green_self_localized37 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s rx sy u v : α → ℝ) {M : ℝ}
    (ha : ∀ᵐ z ∂μ, 0 < a z)
    (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (ht : ∀ᵐ z ∂μ, a z+c z-2 ≤ M)
    (hs : ∀ᵐ z ∂μ, (a z = 1 ∧ b z = 0 ∧ c z = 1) ∨ (r z = rx z ∧ s z = sy z))
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (rx z) (sy z) (u z) (v z)) μ)
    (hN : Integrable (fun z => (rx z)^2+(sy z)^2) μ)
    (hw : (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) =
      -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ)) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      M*(∫ z, (rx z)^2+(sy z)^2 ∂μ) := by
  rw [green_local_forcing37 μ a b c r s rx sy u v hs] at hw
  exact green_self_energy35 μ a b c rx sy u v ha hd ht hE hF hN hw

/-- A conformal derivative has exactly the identity Green tensor, so the
    singular reference gradient contributes no forcing on conformal regions. -/
theorem green_conformal37 (D : ℂ →L[ℝ] ℂ) (hd : 0 < realJacobian32 D)
    (hq : (D Complex.I).re = -(D 1).im) (hs : (D Complex.I).im = (D 1).re) :
    greenEntries32 D = (1,0,1) := by
  unfold realJacobian32 at hd
  rw [hq,hs] at hd
  unfold greenEntries32
  rw [hq,hs]
  have he : (D 1).re*(D 1).re-(-(D 1).im)*(D 1).im = (D 1).re^2+(D 1).im^2 := by ring
  rw [he] at hd
  have hA : ((D 1).re^2+(-(D 1).im)^2)/
      ((D 1).re*(D 1).re-(-(D 1).im)*(D 1).im) = 1 := by
    rw [he, show (D 1).re^2+(-(D 1).im)^2 = (D 1).re^2+(D 1).im^2 by ring,
      div_self (ne_of_gt hd)]
  have hB : (-( (D 1).re*(D 1).im+(-(D 1).im)*(D 1).re )) /
      ((D 1).re*(D 1).re-(-(D 1).im)*(D 1).im) = 0 := by
    rw [show -((D 1).re*(D 1).im+(-(D 1).im)*(D 1).re) = 0 by ring, zero_div]
  have hC : ((D 1).im^2+(D 1).re^2)/
      ((D 1).re*(D 1).re-(-(D 1).im)*(D 1).im) = 1 := by
    rw [he, show (D 1).im^2+(D 1).re^2 = (D 1).re^2+(D 1).im^2 by ring,
      div_self (ne_of_gt hd)]
  exact congrArg₂ Prod.mk hA (congrArg₂ Prod.mk hB hC)

#print axioms green_self_weighted37
#print axioms green_local_forcing37
#print axioms green_self_localized37
#print axioms green_conformal37
end BlochFresh
