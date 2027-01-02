module

public import BlochFresh.GreenDenseTest39

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Pointwise sharp ellipticity gives the Euclidean upper comparison. -/
theorem factor_green_euclidean40 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) :
    ∀ᵐ z ∂(volume.restrict unitDisk), ∀ x y : ℝ,
      tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
        (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 x y ≤
        ((1+k)/(1-k))*(x^2+y^2) := by
  filter_upwards [factor_green_sharp34 h hb hk hk1] with z hz
  intro x y
  have hp : 0 < 1-k := sub_pos.mpr hk1
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using (hz x y).2)

/-- Integration preserves the same comparison constant, without a loss
    from the area of the disk or the number of test functions. -/
theorem green_integrated_upper40 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E N : α → ℝ) (K : ℝ)
    (hE : Integrable E μ) (hN : Integrable N μ)
    (hupper : ∀ᵐ z ∂μ, E z ≤ K*N z) :
    (∫ z, E z ∂μ) ≤ K*(∫ z, N z ∂μ) := by
  have hi := integral_mono_ae hE (hN.const_mul K) hupper
  calc
    (∫ z, E z ∂μ) ≤ (∫ z, K*N z ∂μ) := hi
    _ = _ := by rw [integral_const_mul]

/-- Arbitrarily small ordinary squared-gradient errors imply the
    required weighted self-test. Each witness is a concrete weak test,
    rather than a scalar residual bound supplied by the caller. -/
theorem green_from_euclidean_tests40 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ) (K : ℝ) (hK : 0 < K)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hupper : ∀ᵐ z ∂μ, ∀ x y : ℝ, tensorEnergy28 (a z) (b z) (c z) x y ≤ K*(x^2+y^2))
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (htest : ∀ ε : ℝ, 0 < ε → ∃ x y : α → ℝ,
      Integrable (fun z => (u z-x z)^2+(v z-y z)^2) μ ∧
      (∫ z, (u z-x z)^2+(v z-y z)^2 ∂μ) < ε ∧
      Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z-x z) (v z-y z)) μ ∧
      Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (u z-x z) (v z-y z)) μ ∧
      Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z-x z) (v z-y z)) μ ∧
      Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z)) μ ∧
      Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z)) μ ∧
      (∫ z, tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z) ∂μ) =
        -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z) ∂μ)) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ) := by
  have hdet : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2 := by
    filter_upwards [hd] with z hz
    rw [hz]
    norm_num
  have hpos : ∀ᵐ z ∂μ, ∀ x y : ℝ, 0 ≤ tensorEnergy28 (a z) (b z) (c z) x y := by
    filter_upwards [ha,hdet] with z hz hdz
    intro x y
    exact tensor_quadratic28 _ _ _ _ _ hz hdz
  have he : 0 ≤ (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with z hz
    exact hz (u z) (v z)
  have hw : 0 ≤ (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [ha,hd] with z hz hdz
    simpa [tensorEnergy28,tensorForcing30,tensorMixed28] using
      green_forcing_completion35 (a z) (b z) (c z) (r z) (s z) 0 0 hz hdz
  apply green_weighted_from_dense39 μ a b c r s u v ha hd hE hF hW (by linarith only [he,hw])
  intro ε hε
  obtain ⟨x,y,hN,hsmall,hD,hM,hFd,hMt,hFt,hweak⟩ := htest (ε/K) (div_pos hε hK)
  let D := fun z => tensorEnergy28 (a z) (b z) (c z) (u z-x z) (v z-y z)
  let N := fun z => (u z-x z)^2+(v z-y z)^2
  have hd0 : 0 ≤ (∫ z, D z ∂μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with z hz
    exact hz (u z-x z) (v z-y z)
  have hle : (∫ z, D z ∂μ) ≤ K*(∫ z, N z ∂μ) := by
    apply green_integrated_upper40 μ D N K hD hN
    filter_upwards [hupper] with z hz
    exact hz (u z-x z) (v z-y z)
  have hs : K*(∫ z, N z ∂μ) < ε := by
    change (∫ z, N z ∂μ) < ε/K at hsmall
    have hs' := (lt_div_iff₀ hK).mp hsmall
    simpa only [mul_comm] using hs'
  exact ⟨(∫ z, D z ∂μ),hd0,lt_of_le_of_lt hle hs,
    green_test_residual39 μ a b c r s u v x y ha hd hE hW hM hFd hD hMt hFt hweak⟩

#print axioms factor_green_euclidean40
#print axioms green_integrated_upper40
#print axioms green_from_euclidean_tests40
end BlochFresh
