module

public import Goodman.Global.TargetAdjustedMajorant

@[expose] public section
noncomputable section
namespace Goodman

/-- Even input-index moments of the coefficient majorant. -/
def targetWeightMoment (p n r : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range p, ((j+1 : ℕ) : ℝ)^(2*r) * (D p (j+1) n * ‖b (j+1)‖)

/-- Adjusted moments separate input and target growth at every order. -/
def targetAdjustedMoment (p n r : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range p, ((j+1 : ℕ) : ℝ)^(2*r) * (targetAdjustedWeight p (j+1) n * ‖b (j+1)‖)

theorem target_weight_moment_zero (p n : ℕ) (b : ℕ → ℂ) :
    targetWeightMoment p n 0 b = bound p n b := by
  simp [targetWeightMoment,bound]

theorem target_adjusted_moment_zero (p n : ℕ) (b : ℕ → ℂ) :
    targetAdjustedMoment p n 0 b = targetAdjustedMajorant p n b := by
  simp [targetAdjustedMoment,targetAdjustedMajorant]

/-- Exact common growth for every even adjusted input moment. -/
theorem target_adjusted_moment_growth (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedMoment p (n+t) r b = targetAdjustedGrowth p n t * targetAdjustedMoment p n r b := by
  unfold targetAdjustedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
  rw [target_adjusted_iterated p (j+1) n t (by omega) hjp hn]
  ring

/-- Exact recurrence linking two consecutive even moments. -/
theorem target_weight_moment_step (p n r : ℕ) (b : ℕ → ℂ) :
    (n : ℝ)^2 * targetWeightMoment p n r b - targetWeightMoment p n (r+1) b = targetAdjustedMoment p n r b := by
  unfold targetWeightMoment targetAdjustedMoment targetAdjustedWeight
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : 2*(r+1) = 2*r+2 := by omega
  rw [he,pow_add]
  ring

/-- The moment hierarchy yields exact second-order majorant expansion. -/
theorem target_majorant_second_expansion (p n : ℕ) (b : ℕ → ℂ) :
    (n : ℝ)^4 * bound p n b = (n : ℝ)^2 * targetAdjustedMajorant p n b +
      targetAdjustedMoment p n 1 b + targetWeightMoment p n 2 b := by
  have h0 := target_weight_moment_step p n 0 b
  have h1 := target_weight_moment_step p n 1 b
  rw [target_weight_moment_zero,target_adjusted_moment_zero] at h0
  have hh := congrArg (fun x : ℝ => (n : ℝ)^2*x) h0
  change (n : ℝ)^2*((n : ℝ)^2*bound p n b-targetWeightMoment p n 1 b) = (n : ℝ)^2*targetAdjustedMajorant p n b at hh
  nlinarith only [hh,h1]

/-- Accumulate the finite geometric expansion in descending powers of the target index. -/
def targetMomentExpansion (p n : ℕ) (b : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | r+1 => (n : ℝ)^2 * targetMomentExpansion p n b r + targetAdjustedMoment p n r b

/-- Exact finite expansion at arbitrary order, with an explicit even-moment remainder. -/
theorem target_majorant_moment_expansion (p n r : ℕ) (b : ℕ → ℂ) :
    (n : ℝ)^(2*r) * bound p n b = targetMomentExpansion p n b r + targetWeightMoment p n r b := by
  induction r with
  | zero => simp [targetMomentExpansion,target_weight_moment_zero]
  | succ r ih =>
    have he : 2*(r+1) = 2*r+2 := by omega
    change (n : ℝ)^(2*(r+1)) * bound p n b = targetMomentExpansion p n b (r+1) + targetWeightMoment p n (r+1) b
    rw [he,pow_add,targetMomentExpansion]
    have hh := congrArg (fun x : ℝ => (n : ℝ)^2*x) ih
    have hstep := target_weight_moment_step p n r b
    linear_combination hh + hstep

end Goodman
end
end
