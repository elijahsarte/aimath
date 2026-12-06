module

public import Goodman.Global.TargetMomentRemainder

@[expose] public section
noncomputable section
namespace Goodman

/-- Exact weighted variance, without divisions or nonzero-mass assumptions. -/
theorem finite_weighted_variance_identity (N : ℕ) (w x : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i*w j*(x i-x j)^2) =
      2*((∑ i ∈ Finset.range N, w i)*(∑ i ∈ Finset.range N, w i*x i^2) -
        (∑ i ∈ Finset.range N, w i*x i)^2) := by
  have h (i : ℕ) :
      (∑ j ∈ Finset.range N, w i*w j*(x i-x j)^2) =
        (w i*x i^2)*(∑ j ∈ Finset.range N, w j) -
        (2*(w i*x i))*(∑ j ∈ Finset.range N, w j*x j) +
        w i*(∑ j ∈ Finset.range N, w j*x j^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i ∈ Finset.range N, ((w i*x i^2)*(∑ j ∈ Finset.range N, w j) -
        (2*(w i*x i))*(∑ j ∈ Finset.range N, w j*x j) +
        w i*(∑ j ∈ Finset.range N, w j*x j^2)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] <;> ring

/-- A nonnegative weight system has a nonnegative second central moment. -/
theorem finite_weighted_variance_nonneg (N : ℕ) (w x : ℕ → ℝ)
    (hw : ∀ i ∈ Finset.range N, 0 ≤ w i) :
    (∑ i ∈ Finset.range N, w i*x i)^2 ≤
      (∑ i ∈ Finset.range N, w i)*(∑ i ∈ Finset.range N, w i*x i^2) := by
  have h : 0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i*w j*(x i-x j)^2 := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  rw [finite_weighted_variance_identity N w x] at h
  linarith only [h]

/-- Arbitrary even adjusted moments are log-convex, including zero coefficient jets. -/
theorem target_adjusted_moment_log_convex (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedMoment p n (r+1) b ^ 2 ≤
      targetAdjustedMoment p n r b * targetAdjustedMoment p n (r+2) b := by
  let w : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^(2*r)*(targetAdjustedWeight p (j+1) n*‖b (j+1)‖)
  let x : ℕ → ℝ := fun j => ((j+1 : ℕ) : ℝ)^2
  have hw (j : ℕ) (hj : j ∈ Finset.range p) : 0 ≤ w j := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hkn : ((j+1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j+1 ≤ n by omega)
    have hfac : 0 ≤ (n : ℝ)^2-((j+1 : ℕ) : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hkn) (show 0 ≤ (n : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
    dsimp only [w,targetAdjustedWeight]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (d_nonneg p (j+1) n hjp hn) hfac) (norm_nonneg _))
  have h0 : (∑ j ∈ Finset.range p, w j) = targetAdjustedMoment p n r b := rfl
  have h1 : (∑ j ∈ Finset.range p, w j*x j) = targetAdjustedMoment p n (r+1) b := by
    unfold targetAdjustedMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+1) = 2*r+2 by omega,pow_add]
    ring
  have h2 : (∑ j ∈ Finset.range p, w j*x j^2) = targetAdjustedMoment p n (r+2) b := by
    unfold targetAdjustedMoment
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w,x]
    rw [show 2*(r+2) = 2*r+4 by omega,pow_add]
    ring
  have h := finite_weighted_variance_nonneg p w x hw
  rw [h0,h1,h2] at h
  exact h

end Goodman
end
end
