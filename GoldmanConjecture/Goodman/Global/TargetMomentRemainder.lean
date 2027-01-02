module

public import Goodman.Global.TargetMomentHierarchy

@[expose] public section
noncomputable section
namespace Goodman

/-- The even moment remainder is controlled by the endpoint input weights. -/
theorem target_weight_moment_bounds (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    bound p n b ≤ targetWeightMoment p n r b ∧
      targetWeightMoment p n r b ≤ (p : ℝ)^(2*r)*bound p n b := by
  have hpowers (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (q : ℕ) : x^q ≤ y^q := by
    have hy : 0 ≤ y := hx.trans hxy
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ,pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hx).trans
        (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy q))
  have hw (j : ℕ) (hj : j ∈ Finset.range p) : 0 ≤ D p (j+1) n * ‖b (j+1)‖ := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    exact mul_nonneg (d_nonneg p (j+1) n hjp hn) (norm_nonneg _)
  constructor
  · unfold bound targetWeightMoment
    apply Finset.sum_le_sum
    intro j hj
    have hk : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have h := hpowers 1 ((j+1 : ℕ) : ℝ) (by norm_num) hk (2*r)
    rw [one_pow] at h
    calc
      D p (j+1) n * ‖b (j+1)‖ = 1*(D p (j+1) n * ‖b (j+1)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (hw j hj)
  · unfold bound targetWeightMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hk : ((j+1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hjp
    exact mul_le_mul_of_nonneg_right (hpowers _ _ (by positivity) hk (2*r)) (hw j hj)

/-- The exact finite expansion has a nonnegative, uniformly bounded remainder. -/
theorem target_majorant_moment_remainder (p n r : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    bound p n b ≤ (n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r ∧
      (n : ℝ)^(2*r)*bound p n b-targetMomentExpansion p n b r ≤ (p : ℝ)^(2*r)*bound p n b := by
  have h := target_majorant_moment_expansion p n r b
  obtain ⟨hl,hu⟩ := target_weight_moment_bounds p n r b hn
  exact ⟨by linarith only [h,hl],by linarith only [h,hu]⟩

/-- The remainder can also be bounded using the common-growth adjusted majorant. -/
theorem target_moment_remainder_adjusted (p n r t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    (((n+t : ℕ) : ℝ)^2-(p : ℝ)^2)*targetWeightMoment p (n+t) r b ≤
      (p : ℝ)^(2*r)*(targetAdjustedGrowth p n t*targetAdjustedMajorant p n b) := by
  have hnt : p < n+t := by omega
  have hm : (p : ℝ) ≤ ((n+t : ℕ) : ℝ) := by exact_mod_cast hnt.le
  have hfac : 0 ≤ ((n+t : ℕ) : ℝ)^2-(p : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ ((n+t : ℕ) : ℝ)+(p : ℝ) by positivity)]
  obtain ⟨_,hu⟩ := target_weight_moment_bounds p (n+t) r b hnt
  obtain ⟨hl,_⟩ := target_adjusted_majorant_sandwich p (n+t) b hnt
  rw [← target_adjusted_majorant_iterated p n t b hn]
  calc
    _ ≤ (((n+t : ℕ) : ℝ)^2-(p : ℝ)^2)*((p : ℝ)^(2*r)*bound p (n+t) b) := mul_le_mul_of_nonneg_left hu hfac
    _ = (p : ℝ)^(2*r)*((((n+t : ℕ) : ℝ)^2-(p : ℝ)^2)*bound p (n+t) b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Goodman
end
end
