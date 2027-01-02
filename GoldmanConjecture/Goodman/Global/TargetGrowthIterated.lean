module

public import Goodman.Global.TargetRatioSharp

@[expose] public section
noncomputable section

namespace Goodman

/-- The product of the sharp diagonal growth ratios over successive target steps. -/
def targetGrowthFactor (p n : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => (((n+t : ℕ) : ℝ)+p)/(((n+t : ℕ) : ℝ)+1-p) * targetGrowthFactor p n t

/-- The diagonal growth product is nonnegative for targets above the valence. -/
theorem target_growth_factor_nonneg (p n t : ℕ) (hn : p < n) :
    0 ≤ targetGrowthFactor p n t := by
  induction t with
  | zero => norm_num [targetGrowthFactor]
  | succ t ih =>
    have hnt : (p : ℝ) < ((n+t : ℕ) : ℝ) := by exact_mod_cast (show p < n+t by omega)
    have hp : (0 : ℝ) ≤ p := by positivity
    have hn0 : (0 : ℝ) ≤ ((n+t : ℕ) : ℝ) := by positivity
    rw [targetGrowthFactor]
    exact mul_nonneg (div_nonneg (add_nonneg hn0 hp) (by linarith only [hnt])) ih

/-- Arbitrarily many target steps can be compared using a single product. -/
theorem d_target_iterated_growth (p k n t : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    targetGrowthFactor p n t * D p k n ≤ D p k (n+t) := by
  induction t with
  | zero => simp [targetGrowthFactor]
  | succ t ih =>
    have hnt : p < n+t := by omega
    let q : ℝ := (((n+t : ℕ) : ℝ)+p)/(((n+t : ℕ) : ℝ)+1-p)
    have hnt' : (p : ℝ) < ((n+t : ℕ) : ℝ) := by exact_mod_cast hnt
    have hq : 0 ≤ q := by
      dsimp only [q]
      exact div_nonneg (by positivity) (by linarith only [hnt'])
    have hs := d_target_sharp_ratio p k (n+t) hk hkp hnt
    change targetGrowthFactor p n (t+1)*D p k n ≤ D p k (n+t+1)
    calc
      targetGrowthFactor p n (t+1)*D p k n = q*(targetGrowthFactor p n t*D p k n) := by
        rw [targetGrowthFactor]
        change (q*targetGrowthFactor p n t)*D p k n = _
        exact mul_assoc _ _ _
      _ ≤ q*D p k (n+t) := mul_le_mul_of_nonneg_left ih hq
      _ = (((n+t : ℕ) : ℝ)+p)*D p k (n+t)/(((n+t : ℕ) : ℝ)+1-p) := by
        dsimp only [q]
        ring
      _ ≤ D p k (n+t+1) := hs

/-- The same target growth lower bound applies to the whole Goodman majorant. -/
theorem bound_target_iterated_growth (p n t : ℕ) (b : ℕ → ℂ) (hn : p < n) :
    targetGrowthFactor p n t * bound p n b ≤ bound p (n+t) b := by
  unfold bound
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjp : j+1 ≤ p := by have hh := Finset.mem_range.mp hj; omega
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (d_target_iterated_growth p (j+1) n t (by omega) hjp hn) (norm_nonneg _)

end Goodman
end
end
