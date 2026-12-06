module

public import Goodman.Global.Batch92Promotion

@[expose] public section
noncomputable section
namespace Goodman

/-- The difference of the two moment odds is exactly the unadjusted variance gap. -/
theorem target_moment_ratio_gap (p n r : ℕ) (b : ℕ → ℂ) :
    targetWeightMoment p n (r+1) b * targetAdjustedMoment p n r b -
      targetWeightMoment p n r b * targetAdjustedMoment p n (r+1) b =
    targetWeightMoment p n r b * targetWeightMoment p n (r+2) b -
      targetWeightMoment p n (r+1) b ^ 2 := by
  rw [← target_weight_moment_step p n r b, ← target_weight_moment_step p n (r+1) b]
  ring

/-- The original weighted mean of the squared indices dominates the adjusted mean. -/
theorem target_moment_ratio_order (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetWeightMoment p n r b * targetAdjustedMoment p n (r+1) b ≤
      targetWeightMoment p n (r+1) b * targetAdjustedMoment p n r b := by
  have h := target_moment_ratio_gap p n r b
  have hv := target_weight_moment_log_convex p n r b hn
  linarith only [h,hv]

/-- The initial adjusted mean is a lower bound for every later original mean,
    expressed without division using the exact common growth factor. -/
theorem target_moment_later_ratio_order (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedGrowth p n t *
      (targetWeightMoment p (n+t) r b * targetAdjustedMoment p n (r+1) b) ≤
    targetAdjustedGrowth p n t *
      (targetWeightMoment p (n+t) (r+1) b * targetAdjustedMoment p n r b) := by
  have h := target_moment_ratio_order p (n+t) r b (by omega)
  rw [target_adjusted_moment_growth p n (r+1) t b hn,
    target_adjusted_moment_growth p n r t b hn] at h
  nlinarith only [h]

end Goodman
end
end
