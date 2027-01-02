module

public import Goodman.Global.TargetAdjustedMajorant

@[expose] public section
noncomputable section
namespace Goodman

/-- Exact difference for quadratically normalized target weights. -/
theorem target_quadratic_growth_gap (p k n t : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    targetAdjustedGrowth p n t*((n : ℝ)^2*D p k n)-((n+t : ℕ) : ℝ)^2*D p k (n+t) =
      (k : ℝ)^2*(targetAdjustedGrowth p n t*D p k n-D p k (n+t)) := by
  have h := target_adjusted_iterated p k n t hk hkp hn
  unfold targetAdjustedWeight at h
  linear_combination -h

/-- The normalized row is nonincreasing after dividing out common adjusted growth. -/
theorem target_quadratic_growth_le (p k n t : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    ((n+t : ℕ) : ℝ)^2*D p k (n+t) ≤ targetAdjustedGrowth p n t*((n : ℝ)^2*D p k n) := by
  have h := target_quadratic_growth_gap p k n t hk hkp hn
  have hle := target_adjusted_weight_upper p k n t hk hkp hn
  linarith only [h,mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.mpr hle)]

/-- Quadratic normalization also orders the full coefficient majorant. -/
theorem bound_target_quadratic_growth_le (p n t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    ((n+t : ℕ) : ℝ)^2*bound p (n+t) b ≤ targetAdjustedGrowth p n t*((n : ℝ)^2*bound p n b) := by
  unfold bound
  rw [← mul_assoc (targetAdjustedGrowth p n t),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjp : j+1 ≤ p := by have h := Finset.mem_range.mp hj; omega
  calc
    _ = (((n+t : ℕ) : ℝ)^2*D p (j+1) (n+t))*‖b (j+1)‖ := by ring
    _ ≤ (targetAdjustedGrowth p n t*((n : ℝ)^2*D p (j+1) n))*‖b (j+1)‖ :=
      mul_le_mul_of_nonneg_right (target_quadratic_growth_le p (j+1) n t (by omega) hjp hn) (norm_nonneg _)
    _ = _ := by ring

end Goodman
end
end
