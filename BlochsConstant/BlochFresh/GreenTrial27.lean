module

public import BlochFresh.GreenIntegrals26
public import BlochFresh.VariationalEnergy

@[expose] public section
open MeasureTheory
noncomputable section
namespace BlochFresh

/-- Integrate the nonnegative energy of v-s*w to obtain a quantitative
    lower bound on the actual Green correction. E is the correction
    energy, M the mixed bilinear term, and D the trial energy density. -/
theorem green_trial_integral27 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E M D : α → ℝ)
    (hE : Integrable E μ) (hM : Integrable M μ) (hD : Integrable D μ)
    (hd : 0 < (∫ x, D x ∂μ))
    (hpos : ∀ s : ℝ, ∀ᵐ x ∂μ, 0 ≤ E x-2*s*M x+s^2*D x) :
    (∫ x, M x ∂μ)^2/(∫ x, D x ∂μ) ≤ (∫ x, E x ∂μ) := by
  apply BlochStructural.residual_energy _ _ _ hd
  intro s
  have hM' : Integrable (fun x => (2*s)*M x) μ := hM.const_mul (2*s)
  have hD' : Integrable (fun x => s^2*D x) μ := hD.const_mul (s^2)
  have h := integral_nonneg_of_ae (hpos s)
  have hadd : (∫ x, E x-2*s*M x+s^2*D x ∂μ) =
      (∫ x, E x-2*s*M x ∂μ) + (∫ x, s^2*D x ∂μ) :=
    integral_add (hE.sub hM') hD'
  have hsub : (∫ x, E x-2*s*M x ∂μ) =
      (∫ x, E x ∂μ) - (∫ x, 2*s*M x ∂μ) :=
    integral_sub hE hM'
  have hm : (∫ x, 2*s*M x ∂μ) = 2*s*(∫ x, M x ∂μ) := by
    rw [integral_const_mul]
  have hd' : (∫ x, s^2*D x ∂μ) = s^2*(∫ x, D x ∂μ) := by
    rw [integral_const_mul]
  rw [hadd, hsub, hm, hd'] at h
  exact h

/-- Retain the trial improvement rather than discarding the Green energy.
    L is the log normalized radius ratio of the same raw deformation. -/
theorem green_trial_log27 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E M D I q w : α → ℝ) {L t k shape : ℝ}
    (hE : Integrable E μ) (hM : Integrable M μ) (hD : Integrable D μ)
    (hd : 0 < (∫ x, D x ∂μ))
    (hpos : ∀ s : ℝ, ∀ᵐ x ∂μ, 0 ≤ E x-2*s*M x+s^2*D x)
    (hI : Integrable I μ) (hq : Integrable q μ) (hw : Integrable w μ)
    (hpoint : ∀ᵐ x ∂μ, I x ≤ t*q x+k*w x)
    (hlog : L ≤ (∫ x, I x ∂μ)+shape-(∫ x, E x ∂μ)) :
    L ≤ t*(∫ x, q x ∂μ)+k*(∫ x, w x ∂μ)+shape-
      (∫ x, M x ∂μ)^2/(∫ x, D x ∂μ) := by
  have he := green_trial_integral27 μ E M D hE hM hD hd hpos
  have hi := green_comparison_integral26 μ I q w hI hq hw hpoint
  linarith

/-- If a trial residual is certified, the already proved revision-24
    scalar gain retains that additional energy instead of losing it. -/
theorem central_trial_gain27 {q rem shape E L gain : ℝ}
    (hq : q ≤ -2022/1000000)
    (hr : rem ≤ (301/100 : ℝ)*Real.log (100/23)*t24^2)
    (hs : shape ≤ (113/100 : ℝ)*t24^2)
    (he : gain ≤ E)
    (hL : L ≤ t24*q+rem+shape-E) : L ≤ -gain24-gain := by
  have h : L+gain ≤ t24*q+rem+shape-(0 : ℝ) := by linarith
  have hg := central_gain24 hq hr hs (le_refl (0 : ℝ)) h
  linarith

#print axioms green_trial_integral27
#print axioms green_trial_log27
#print axioms central_trial_gain27
end BlochFresh
