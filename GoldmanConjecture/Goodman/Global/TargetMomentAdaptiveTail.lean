module

public import Goodman.Global.TargetMomentVariance

@[expose] public section
noncomputable section
namespace Goodman

/-- At every order the adjusted moment sandwiches the actual remainder. -/
theorem target_adjusted_moment_sandwich (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    ((n : ℝ)^2-(p : ℝ)^2)*targetWeightMoment p n r b ≤ targetAdjustedMoment p n r b ∧
      targetAdjustedMoment p n r b ≤ ((n : ℝ)^2-1)*targetWeightMoment p n r b := by
  have hw (j : ℕ) (hj : j ∈ Finset.range p) :
      0 ≤ ((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖) := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    exact mul_nonneg (by positivity) (mul_nonneg (d_nonneg p (j+1) n hjp hn) (norm_nonneg _))
  constructor
  · unfold targetWeightMoment targetAdjustedMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hle : ((j+1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hjp
    have hsq : ((j+1 : ℕ) : ℝ)^2 ≤ (p : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (p : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
    unfold targetAdjustedWeight
    calc
      _ ≤ ((n : ℝ)^2-((j+1 : ℕ) : ℝ)^2)*(((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsq]) (hw j hj)
      _ = _ := by ring
  · unfold targetWeightMoment targetAdjustedMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hle : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hsq : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ ((j+1 : ℕ) : ℝ)+1 by positivity)]
    unfold targetAdjustedWeight
    calc
      _ = ((n : ℝ)^2-((j+1 : ℕ) : ℝ)^2)*(((j+1 : ℕ) : ℝ)^(2*r)*(D p (j+1) n*‖b (j+1)‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsq]) (hw j hj)

/-- The actual adjusted moment gives a two-sided adaptive tail bound. -/
theorem target_moment_adaptive_expansion_tail (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    ((n : ℝ)^2-(p : ℝ)^2)*((n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r) ≤ targetAdjustedMoment p n r b ∧
    targetAdjustedMoment p n r b ≤ ((n : ℝ)^2-1)*((n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r) := by
  have he := target_majorant_moment_expansion p n r b
  have h : (n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r = targetWeightMoment p n r b := by linarith only [he]
  rw [h]
  exact target_adjusted_moment_sandwich p n r b hn

/-- A two-sided tail prediction uses the adjusted moment at the initial target. -/
theorem target_moment_adaptive_growth_tail (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    (((n+t : ℕ) : ℝ)^2-(p : ℝ)^2)*targetWeightMoment p (n+t) r b ≤
      targetAdjustedGrowth p n t*targetAdjustedMoment p n r b ∧
    targetAdjustedGrowth p n t*targetAdjustedMoment p n r b ≤
      (((n+t : ℕ) : ℝ)^2-1)*targetWeightMoment p (n+t) r b := by
  rw [← target_adjusted_moment_growth p n r t b hn]
  exact target_adjusted_moment_sandwich p (n+t) r b (by omega)

end Goodman
end
end
