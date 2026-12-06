module

public import Goodman.Global.TargetAdjustedGrowth

@[expose] public section
noncomputable section
namespace Goodman

/-- Weighted majorant with the target quadratic denominator removed. -/
def targetAdjustedMajorant (p n : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range p, targetAdjustedWeight p (j+1) n * ‖b (j+1)‖

theorem target_adjusted_growth_nonneg (p n t : ℕ) (hn : p < n) :
    0 ≤ targetAdjustedGrowth p n t := by
  induction t with
  | zero => norm_num [targetAdjustedGrowth]
  | succ t ih =>
    have hnt : (p : ℝ) < ((n+t : ℕ) : ℝ) := by exact_mod_cast (show p < n+t by omega)
    rw [targetAdjustedGrowth]
    exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hnt.le)) ih

/-- The entire adjusted majorant has exact common growth. -/
theorem target_adjusted_majorant_iterated (p n t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedMajorant p (n+t) b = targetAdjustedGrowth p n t * targetAdjustedMajorant p n b := by
  unfold targetAdjustedMajorant
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
  rw [target_adjusted_iterated p (j+1) n t (by omega) hjp hn, mul_assoc]

/-- Sandwich the adjusted sum between the extremal quadratic factors. -/
theorem target_adjusted_majorant_sandwich (p n : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    ((n : ℝ)^2-(p : ℝ)^2)*bound p n b ≤ targetAdjustedMajorant p n b ∧
      targetAdjustedMajorant p n b ≤ ((n : ℝ)^2-1)*bound p n b := by
  have hw (j : ℕ) (hj : j ∈ Finset.range p) :
      0 ≤ D p (j+1) n * ‖b (j+1)‖ := by
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    exact mul_nonneg (d_nonneg p (j+1) n hjp hn) (norm_nonneg _)
  constructor
  · unfold targetAdjustedMajorant bound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    have hle : ((j+1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hjp
    have hsq : ((j+1 : ℕ) : ℝ)^2 ≤ (p : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (p : ℝ)+((j+1 : ℕ) : ℝ) by positivity)]
    unfold targetAdjustedWeight
    calc
      _ ≤ ((n : ℝ)^2-((j+1 : ℕ) : ℝ)^2)*(D p (j+1) n*‖b (j+1)‖) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsq]) (hw j hj)
      _ = _ := by ring
  · unfold targetAdjustedMajorant bound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hle : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
    have hsq : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ ((j+1 : ℕ) : ℝ)+1 by positivity)]
    unfold targetAdjustedWeight
    calc
      _ = ((n : ℝ)^2-((j+1 : ℕ) : ℝ)^2)*(D p (j+1) n*‖b (j+1)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsq]) (hw j hj)

/-- Two-sided target growth for the original Goodman majorant. -/
theorem bound_target_adjusted_two_sided (p n t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedGrowth p n t * (((n : ℝ)^2-(p : ℝ)^2)*bound p n b) ≤
      (((n+t : ℕ) : ℝ)^2-1)*bound p (n+t) b ∧
    (((n+t : ℕ) : ℝ)^2-(p : ℝ)^2)*bound p (n+t) b ≤
      targetAdjustedGrowth p n t * (((n : ℝ)^2-1)*bound p n b) := by
  obtain ⟨hl,hu⟩ := target_adjusted_majorant_sandwich p n b hn
  obtain ⟨hl',hu'⟩ := target_adjusted_majorant_sandwich p (n+t) b (by omega)
  have he := target_adjusted_majorant_iterated p n t b hn
  have hg := target_adjusted_growth_nonneg p n t hn
  constructor
  · rw [he] at hu'
    exact (mul_le_mul_of_nonneg_left hl hg).trans hu'
  · rw [he] at hl'
    exact hl'.trans (mul_le_mul_of_nonneg_left hu hg)

/-- The common adjusted factor also bounds the unadjusted weight from above. -/
theorem target_adjusted_weight_upper (p k n t : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    D p k (n+t) ≤ targetAdjustedGrowth p n t * D p k n := by
  let m : ℝ := ((n+t : ℕ) : ℝ)
  let g : ℝ := targetAdjustedGrowth p n t
  have h := target_adjusted_iterated p k n t hk hkp hn
  change D p k (n+t)*(m^2-(k : ℝ)^2) = g*(D p k n*((n : ℝ)^2-(k : ℝ)^2)) at h
  have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hnm : (n : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (show n ≤ n+t by omega)
  have hq : 0 < m^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < m-(k : ℝ) by linarith only [hnm,hkn]) (show 0 < m+(k : ℝ) by linarith only [hnm,hkn,show 0 ≤ (k : ℝ) by positivity])]
  have hsq : (n : ℝ)^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnm) (show 0 ≤ m+(n : ℝ) by dsimp only [m]; positivity)]
  have hg : 0 ≤ g*D p k n := mul_nonneg (target_adjusted_growth_nonneg p n t hn) (d_nonneg p k n hkp hn)
  have hc : D p k (n+t)*(m^2-(k : ℝ)^2) ≤ (g*D p k n)*(m^2-(k : ℝ)^2) := by
    calc
      _ = (g*D p k n)*((n : ℝ)^2-(k : ℝ)^2) := by rw [h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsq]) hg
  change D p k (n+t) ≤ g*D p k n
  by_contra hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hq)

/-- Exact target separation gives a sharp two-sided row comparison at the input endpoints. -/
theorem bound_target_adjusted_endpoint_growth (p n t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetAdjustedGrowth p n t * (((n : ℝ)^2-(p : ℝ)^2)*bound p n b) ≤
      (((n+t : ℕ) : ℝ)^2-(p : ℝ)^2)*bound p (n+t) b ∧
    (((n+t : ℕ) : ℝ)^2-1)*bound p (n+t) b ≤
      targetAdjustedGrowth p n t * (((n : ℝ)^2-1)*bound p n b) := by
  let g := targetAdjustedGrowth p n t
  let m : ℝ := ((n+t : ℕ) : ℝ)
  have hrow (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
      g*((n : ℝ)^2-(p : ℝ)^2)*D p k n ≤ (m^2-(p : ℝ)^2)*D p k (n+t) ∧
      (m^2-1)*D p k (n+t) ≤ g*((n : ℝ)^2-1)*D p k n := by
    have he := target_adjusted_iterated p k n t hk hkp hn
    change D p k (n+t)*(m^2-(k : ℝ)^2) = g*(D p k n*((n : ℝ)^2-(k : ℝ)^2)) at he
    have hle : D p k (n+t) ≤ g*D p k n := target_adjusted_weight_upper p k n t hk hkp hn
    have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hpk : 0 ≤ (p : ℝ)^2-(k : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hkp') (show 0 ≤ (p : ℝ)+k by positivity)]
    have hk1 : 0 ≤ (k : ℝ)^2-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ)+1 by positivity)]
    exact ⟨by nlinarith only [he,mul_nonneg hpk (sub_nonneg.mpr hle)],
      by nlinarith only [he,mul_nonneg hk1 (sub_nonneg.mpr hle)]⟩
  constructor
  · change g*(((n : ℝ)^2-(p : ℝ)^2)*bound p n b) ≤ (m^2-(p : ℝ)^2)*bound p (n+t) b
    unfold bound
    rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrow (j+1) (by omega) hjp).1 (norm_nonneg _)
  · change (m^2-1)*bound p (n+t) b ≤ g*(((n : ℝ)^2-1)*bound p n b)
    unfold bound
    rw [← mul_assoc g,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrow (j+1) (by omega) hjp).2 (norm_nonneg _)

end Goodman
end
end
