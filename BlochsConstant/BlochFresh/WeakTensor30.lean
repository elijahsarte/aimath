module

public import BlochFresh.CentralFactor30

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- The forcing density in the weak equation for the correction is
    (T-I) times the reference gradient paired with the trial gradient. -/
def tensorForcing30 (a b c rx ry u v : ℝ) : ℝ :=
  tensorMixed28 (a-1) b (c-1) rx ry u v

/-- Evaluate a weak correction equation with a concrete trial gradient.
    The mixed correction term is eliminated by the weak equation, yielding
    a bound in terms of the reference gradient and the deformation tensor. -/
theorem tensor_forcing_energy30 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c x y rx ry u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hdet : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (x z) (y z)) μ)
    (hM : Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z)) μ)
    (hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hd : 0 < (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ))
    (hweak : (∫ z, tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z) ∂μ) =
      -(∫ z, tensorForcing30 (a z) (b z) (c z) (rx z) (ry z) (u z) (v z) ∂μ)) :
    (∫ z, tensorForcing30 (a z) (b z) (c z) (rx z) (ry z) (u z) (v z) ∂μ)^2 /
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (x z) (y z) ∂μ) := by
  have h := tensor_trial_integral28 μ a b c x y u v ha hdet hE hM hD hd
  rw [hweak, neg_sq] at h
  exact h

/-- The sharpened revision-29 scalar estimate retains the forcing gain
    obtained from any admissible test of the actual weak equation. -/
theorem central_trial_gain30 {q rem shape E L gain : ℝ}
    (hq : q ≤ -2022/1000000)
    (hr : rem ≤ (3000001/1000000 : ℝ)*Real.log (2000/467)*t29^2)
    (hs : shape ≤ (1125001/1000000 : ℝ)*t29^2)
    (he : gain ≤ E) (hL : L ≤ t29*q+rem+shape-E) : L ≤ -gain29-gain := by
  have h : L+gain ≤ t29*q+rem+shape-(0 : ℝ) := by linarith
  have hg := central_gain29 hq hr hs (le_refl (0 : ℝ)) h
  linarith

#print axioms tensor_forcing_energy30
#print axioms central_trial_gain30
end BlochFresh
