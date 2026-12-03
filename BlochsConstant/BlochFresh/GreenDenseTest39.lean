module

public import BlochFresh.GreenTestError38

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Arbitrarily small nonnegative energy errors force the self-test residual
    to vanish. This uses neither a chosen convergent sequence nor division
    by the energy coefficient. -/
theorem green_residual_zero39 (C R : ℝ) (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ D < ε ∧ R^2 ≤ C*D) : R = 0 := by
  by_contra hn
  have hp : 0 < R^2 := sq_pos_of_ne_zero hn
  have hc : 0 < C+1 := by linarith
  obtain ⟨D,hD,hsmall,hres⟩ := h (R^2/(C+1)) (div_pos hp hc)
  have hh := (lt_div_iff₀ hc).mp hsmall
  nlinarith only [hh,hD,hres]

/-- A concrete test and its difference from the correction give an exact
    decomposition of the self-test residual. -/
theorem green_test_residual39 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v x y : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (hM : Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (u z-x z) (v z-y z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z-x z) (v z-y z)) μ)
    (hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z-x z) (v z-y z)) μ)
    (hMt : Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z)) μ)
    (hFt : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z)) μ)
    (hw : (∫ z, tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z) ∂μ) =
      -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z) ∂μ)) :
    ((∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)+
      (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ))^2 ≤
      2*((∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)+
        (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ))*
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z-x z) (v z-y z) ∂μ) := by
  have hd' : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2 := by
    filter_upwards [hd] with z hz
    rw [hz]
    norm_num
  have hm := green_mixed_square38 μ a b c u v (fun z => u z-x z) (fun z => v z-y z) ha hd' hE hM hD
  have hf := green_forcing_square38 μ a b c r s (fun z => u z-x z) (fun z => v z-y z) ha hd hW hF hD
  let M := fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (u z-x z) (v z-y z)
  let F := fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z-x z) (v z-y z)
  let Mt := fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z)
  let Ft := fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z)
  have hme : (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) =
      (∫ z, M z+Mt z ∂μ) := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [M,Mt,tensorEnergy28,tensorMixed28]
    ring
  have hfe : (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ) =
      (∫ z, F z+Ft z ∂μ) := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [F,Ft,tensorForcing30,tensorMixed28]
    ring
  have hma : (∫ z, M z+Mt z ∂μ) = (∫ z, M z ∂μ)+(∫ z, Mt z ∂μ) := integral_add hM hMt
  have hfa : (∫ z, F z+Ft z ∂μ) = (∫ z, F z ∂μ)+(∫ z, Ft z ∂μ) := integral_add hF hFt
  rw [hma] at hme
  rw [hfa] at hfe
  change (∫ z, Mt z ∂μ) = -(∫ z, Ft z ∂μ) at hw
  have hr : (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)+
      (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ) =
      (∫ z, M z ∂μ)+(∫ z, F z ∂μ) := by linarith only [hme,hfe,hw]
  exact green_weak_error38 _ _ _ _ _ _ hm hf hr

/-- Quantitative density suffices for the actual weighted energy estimate.
    The hypothesis only supplies arbitrarily small test errors, not an
    independent limit or an assumed self-test identity. -/
theorem green_weighted_from_dense39 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (hC : 0 ≤ 2*((∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)+
      (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ D < ε ∧
      ((∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)+
        (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ))^2 ≤
      2*((∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)+
        (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ))*D) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ) := by
  have hz := green_residual_zero39 _ _ hC happrox
  apply green_self_weighted37 μ a b c r s u v ha hd hE hF hW
  linarith only [hz]

#print axioms green_residual_zero39
#print axioms green_test_residual39
#print axioms green_weighted_from_dense39
end BlochFresh
