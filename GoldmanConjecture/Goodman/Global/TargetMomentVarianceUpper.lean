module

public import Goodman.Global.TargetMomentRatioGap

@[expose] public section
noncomputable section
namespace Goodman

/-- Endpoint secant bound for a weighted second moment on a closed interval. -/
theorem finite_weighted_second_secant (N : ℕ) (w x : ℕ → ℝ) (L U : ℝ)
    (hw : ∀ j ∈ Finset.range N, 0 ≤ w j)
    (hx : ∀ j ∈ Finset.range N, L ≤ x j ∧ x j ≤ U) :
    (∑ j ∈ Finset.range N, w j*x j^2) ≤
      (L+U)*(∑ j ∈ Finset.range N, w j*x j)-L*U*(∑ j ∈ Finset.range N, w j) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have h := mul_nonneg (hw j hj) (mul_nonneg (sub_nonneg.mpr (hx j hj).1) (sub_nonneg.mpr (hx j hj).2))
  nlinarith only [h]

/-- Sharp upper bound for the unnormalized weighted variance, including zero mass. -/
theorem finite_weighted_variance_upper (N : ℕ) (w x : ℕ → ℝ) (L U : ℝ)
    (hw : ∀ j ∈ Finset.range N, 0 ≤ w j)
    (hx : ∀ j ∈ Finset.range N, L ≤ x j ∧ x j ≤ U) :
    let W := ∑ j ∈ Finset.range N, w j
    let M := ∑ j ∈ Finset.range N, w j*x j
    let V := ∑ j ∈ Finset.range N, w j*x j^2
    W*V-M^2 ≤ (M-L*W)*(U*W-M) := by
  have h := finite_weighted_second_secant N w x L U hw hx
  have hw0 : 0 ≤ ∑ j ∈ Finset.range N, w j := Finset.sum_nonneg hw
  have hh := mul_le_mul_of_nonneg_left h hw0
  dsimp only
  nlinarith only [hh]

theorem target_weight_moment_variance_upper (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n r b * targetWeightMoment p n (r+2) b - targetWeightMoment p n (r+1) b ^ 2 ≤
      (targetWeightMoment p n (r+1) b-targetWeightMoment p n r b)*
      ((p : ℝ)^2*targetWeightMoment p n r b-targetWeightMoment p n (r+1) b) := by
  let w : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖)
  let x : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^2
  have hw (j : ℕ) (hj : j ∈ Finset.range p) : 0 ≤ w j := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    dsimp only [w]
    exact mul_nonneg (by positivity) (mul_nonneg (d_nonneg p (j+1) n hjp hn) (norm_nonneg _))
  have h0 : (∑ j ∈ Finset.range p, w j) = targetWeightMoment p n r b := rfl
  have h1 : (∑ j ∈ Finset.range p, w j*x j) = targetWeightMoment p n (r+1) b := by
    unfold targetWeightMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+1) = 2*r+2 by omega,pow_add]
    ring
  have h2 : (∑ j ∈ Finset.range p, w j*x j^2) = targetWeightMoment p n (r+2) b := by
    unfold targetWeightMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+2) = 2*r+4 by omega,pow_add]
    ring
  have hx (j : ℕ) (hj : j ∈ Finset.range p) : (1:ℝ) ≤ x j ∧ x j ≤ (p:ℝ)^2 := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hk : ((j+1 : ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast hjp
    have hk1 : (1:ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    dsimp only [x]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ ((j+1 : ℕ) : ℝ)+1 by positivity)],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ (p:ℝ)+((j+1 : ℕ) : ℝ) by positivity)]⟩
  have h := finite_weighted_variance_upper p w x 1 ((p:ℝ)^2) hw hx
  dsimp only at h
  rw [h0,h1,h2,one_mul] at h
  exact h

/-- The adjustment-induced mean gap is bounded by the endpoint variance. -/
theorem target_moment_ratio_gap_upper (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n (r+1) b * targetAdjustedMoment p n r b -
      targetWeightMoment p n r b * targetAdjustedMoment p n (r+1) b ≤
      (targetWeightMoment p n (r+1) b-targetWeightMoment p n r b)*
      ((p : ℝ)^2*targetWeightMoment p n r b-targetWeightMoment p n (r+1) b) := by
  rw [target_moment_ratio_gap]
  exact target_weight_moment_variance_upper p n r b hn

end Goodman
end
end
