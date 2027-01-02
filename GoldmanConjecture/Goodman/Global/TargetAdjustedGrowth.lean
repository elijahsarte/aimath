module

public import Goodman.Global.TargetGrowthIterated

@[expose] public section
noncomputable section
namespace Goodman

/-- Removing the target quadratic denominator separates input and target. -/
def targetAdjustedWeight (p k n : ℕ) : ℝ := D p k n*((n : ℝ)^2-(k : ℝ)^2)

theorem target_adjusted_step (p k n : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    targetAdjustedWeight p k (n+1) = ((n : ℝ)+p+1)/((n : ℝ)-p)*targetAdjustedWeight p k n := by
  have hn' : (p : ℝ) < n := by exact_mod_cast hn
  have h := d_target_step_identity p k n hk hkp hn
  unfold targetAdjustedWeight
  simp only [Nat.cast_add,Nat.cast_one]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hn'))).2
  calc
    _ = D p k n*((n : ℝ)+p+1)*((n : ℝ)^2-(k : ℝ)^2) := by
      linear_combination h
    _ = _ := by ring

/-- The common target growth factor is independent of the input index. -/
def targetAdjustedGrowth (p n : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => (((n+t : ℕ) : ℝ)+p+1)/(((n+t : ℕ) : ℝ)-p)*targetAdjustedGrowth p n t

theorem target_adjusted_iterated (p k n t : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    targetAdjustedWeight p k (n+t) = targetAdjustedGrowth p n t*targetAdjustedWeight p k n := by
  induction t with
  | zero => simp [targetAdjustedGrowth]
  | succ t ih =>
    change targetAdjustedWeight p k (n+t+1) = targetAdjustedGrowth p n (t+1)*targetAdjustedWeight p k n
    rw [target_adjusted_step p k (n+t) hk hkp (by omega), ih, targetAdjustedGrowth]
    exact (mul_assoc _ _ _).symm

/-- Exact cross-product separation, without division by a weight. -/
theorem target_adjusted_cross (p k l n t : ℕ) (hk : 0 < k) (hkp : k ≤ p)
    (hl : 0 < l) (hlp : l ≤ p) (hn : p < n) :
    targetAdjustedWeight p k (n+t)*targetAdjustedWeight p l n =
      targetAdjustedWeight p k n*targetAdjustedWeight p l (n+t) := by
  rw [target_adjusted_iterated p k n t hk hkp hn, target_adjusted_iterated p l n t hl hlp hn]
  ring

end Goodman
end
end
