module

public import BlochFresh.GreenEuclideanDensity40

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Absolute mixed pairing dominated by the sum of two energies. -/
theorem green_mixed_domination41 (a b c x y u v : ℝ)
    (ha : 0 < a) (hd : 0 ≤ a*c-b^2) :
    |tensorMixed28 a b c x y u v| ≤
      (tensorEnergy28 a b c x y+tensorEnergy28 a b c u v)/2 := by
  have hp := tensor_trial_point28 a b c x y u v 1 ha hd
  have hm := tensor_trial_point28 a b c x y u v (-1) ha hd
  apply abs_le.mpr
  constructor <;> linarith only [hp,hm]

/-- The forcing pairing is dominated by the weighted reference energy
    and the test energy, even when the reference itself has a pole. -/
theorem green_forcing_domination41 (a b c r s u v : ℝ)
    (ha : 0 < a) (hd : a*c-b^2 = 1) :
    |tensorForcing30 a b c r s u v| ≤
      ((a+c-2)*(r^2+s^2)+tensorEnergy28 a b c u v)/2 := by
  have hp := green_forcing_completion35 a b c r s u v ha hd
  have hm := green_forcing_completion35 a b c r s (-u) (-v) ha hd
  have he : tensorEnergy28 a b c (-u) (-v) = tensorEnergy28 a b c u v := by
    unfold tensorEnergy28
    ring
  have hf : tensorForcing30 a b c r s (-u) (-v) = -tensorForcing30 a b c r s u v := by
    unfold tensorForcing30 tensorMixed28
    ring
  rw [he,hf] at hm
  apply abs_le.mpr
  constructor <;> linarith only [hp,hm]

/-- Real-valued measurable pairings dominated by integrable energies are
    integrable. No global square integrability of the reference is needed. -/
theorem green_integrable_domination41 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E D F : α → ℝ)
    (hE : Integrable E μ) (hD : Integrable D μ)
    (hF : AEStronglyMeasurable F μ)
    (hbound : ∀ᵐ z ∂μ, |F z| ≤ (E z+D z)/2) : Integrable F μ := by
  have hsum : Integrable (fun z => (1/2 : ℝ)*(E z+D z)) μ :=
    (hE.add hD).const_mul (1/2)
  apply hsum.mono' hF
  filter_upwards [hbound] with z hz
  rw [Real.norm_eq_abs]
  linarith only [hz]

/-- The ordinary squared gradient controls integrability of its energy. -/
theorem green_energy_integrable41 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E N : α → ℝ) (K : ℝ)
    (hN : Integrable N μ) (hE : AEStronglyMeasurable E μ)
    (hbound : ∀ᵐ z ∂μ, 0 ≤ E z ∧ E z ≤ K*N z) : Integrable E μ := by
  apply (hN.const_mul K).mono' hE
  filter_upwards [hbound] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
  exact hz.2

/-- The integrability of the forcing pairing follows from the two energies
    and its measurability rather than being an independent analytic input. -/
theorem green_forcing_integrable41 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : AEStronglyMeasurable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ) :
    Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ := by
  apply green_integrable_domination41 μ _ _ _ hW hE hF
  filter_upwards [ha,hd] with z hz hdz
  exact green_forcing_domination41 _ _ _ _ _ _ _ hz hdz

/-- The mixed pairing has the analogous integrability consequence. -/
theorem green_mixed_integrable41 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c x y u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (x z) (y z)) μ)
    (hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hM : AEStronglyMeasurable (fun z => tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z)) μ) :
    Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z)) μ := by
  apply green_integrable_domination41 μ _ _ _ hE hD hM
  filter_upwards [ha,hd] with z hz hdz
  exact green_mixed_domination41 _ _ _ _ _ _ _ hz hdz

/-- Euclidean tests require only ordinary gradient integrability, weighted
    reference energy, measurability and the weak identity. The five
    separate tensor-pairing integrability premises are discharged here. -/
theorem green_from_measurable_tests41 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ) (K : ℝ) (hK : 0 < K)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hupper : ∀ᵐ z ∂μ, ∀ x y : ℝ, tensorEnergy28 (a z) (b z) (c z) x y ≤ K*(x^2+y^2))
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : AEStronglyMeasurable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (htest : ∀ ε : ℝ, 0 < ε → ∃ x y : α → ℝ,
      Integrable (fun z => (u z-x z)^2+(v z-y z)^2) μ ∧
      (∫ z, (u z-x z)^2+(v z-y z)^2 ∂μ) < ε ∧
      Integrable (fun z => (x z)^2+(y z)^2) μ ∧
      AEStronglyMeasurable (fun z => tensorEnergy28 (a z) (b z) (c z) (x z) (y z)) μ ∧
      AEStronglyMeasurable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z-x z) (v z-y z)) μ ∧
      AEStronglyMeasurable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (u z-x z) (v z-y z)) μ ∧
      AEStronglyMeasurable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z-x z) (v z-y z)) μ ∧
      AEStronglyMeasurable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z)) μ ∧
      AEStronglyMeasurable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z)) μ ∧
      (∫ z, tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z) ∂μ) =
        -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z) ∂μ)) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ) := by
  have hdet : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2 := by
    filter_upwards [hd] with z hz
    rw [hz]
    norm_num
  have hpair : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ :=
    green_forcing_integrable41 μ a b c r s u v ha hd hW hE hF
  apply green_from_euclidean_tests40 μ a b c r s u v K hK ha hd hupper hE hpair hW
  intro ε hε
  obtain ⟨x,y,hN,hsmall,hNt,hEtm,hDm,hMm,hFdm,hMtm,hFtm,hw⟩ := htest ε hε
  have hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z-x z) (v z-y z)) μ := by
    apply green_energy_integrable41 μ _ _ K hN hDm
    filter_upwards [ha,hdet,hupper] with z hz hdz hu
    exact ⟨tensor_quadratic28 _ _ _ _ _ hz hdz,hu _ _⟩
  have hEt : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (x z) (y z)) μ := by
    apply green_energy_integrable41 μ _ _ K hNt hEtm
    filter_upwards [ha,hdet,hupper] with z hz hdz hu
    exact ⟨tensor_quadratic28 _ _ _ _ _ hz hdz,hu _ _⟩
  exact ⟨x,y,hN,hsmall,hD,
    green_mixed_integrable41 μ a b c u v (fun z => u z-x z) (fun z => v z-y z) ha hdet hE hD hMm,
    green_forcing_integrable41 μ a b c r s (fun z => u z-x z) (fun z => v z-y z) ha hd hW hD hFdm,
    green_mixed_integrable41 μ a b c u v x y ha hdet hE hEt hMtm,
    green_forcing_integrable41 μ a b c r s x y ha hd hW hEt hFtm,hw⟩

#print axioms green_mixed_domination41
#print axioms green_forcing_domination41
#print axioms green_integrable_domination41
#print axioms green_energy_integrable41
#print axioms green_forcing_integrable41
#print axioms green_mixed_integrable41
#print axioms green_from_measurable_tests41
end BlochFresh
