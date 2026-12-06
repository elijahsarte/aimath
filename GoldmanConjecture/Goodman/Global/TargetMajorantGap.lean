module

public import Goodman.Global.TargetAdjustedMajorant

@[expose] public section
noncomputable section
namespace Goodman

/-- The exact quadratic correction to the adjusted majorant. -/
theorem target_majorant_quadratic_gap (p n : ℕ) (b : ℕ → ℂ) :
    (n : ℝ)^2 * bound p n b - targetAdjustedMajorant p n b =
      ∑ j ∈ Finset.range p, ((j+1 : ℕ) : ℝ)^2 * (D p (j+1) n * ‖b (j+1)‖) := by
  unfold bound targetAdjustedMajorant targetAdjustedWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Uniform lower and upper bounds on the quadratic correction. -/
theorem target_majorant_quadratic_gap_bounds (p n : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    bound p n b ≤ (n : ℝ)^2 * bound p n b - targetAdjustedMajorant p n b ∧
    (n : ℝ)^2 * bound p n b - targetAdjustedMajorant p n b ≤ (p : ℝ)^2 * bound p n b := by
  obtain ⟨hl,hu⟩ := target_adjusted_majorant_sandwich p n b hn
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

/-- Relative error bound after common growth, in cleared-denominator form. -/
theorem target_majorant_normalized_gap (p n t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    let m : ℝ := ((n+t : ℕ) : ℝ)
    let A := targetAdjustedGrowth p n t * targetAdjustedMajorant p n b
    (m^2-(p : ℝ)^2)*(m^2*bound p (n+t) b-A) ≤ (p : ℝ)^2*A := by
  dsimp only
  rw [← target_adjusted_majorant_iterated p n t b hn]
  obtain ⟨hl,_⟩ := target_adjusted_majorant_sandwich p (n+t) b (by omega)
  have hm : 0 ≤ ((n+t : ℕ) : ℝ)^2 := sq_nonneg _
  have hh := mul_le_mul_of_nonneg_left hl hm
  nlinarith only [hh]

end Goodman
end
end
