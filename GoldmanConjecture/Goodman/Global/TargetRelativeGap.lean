module

public import Goodman.Global.TargetInputCeiling

@[expose] public section
noncomputable section
namespace Goodman

/-- Exact distance from the relative weight ceiling after clearing the positive target denominator. -/
theorem target_relative_ceiling_gap (p k l n t : ℕ) (hk : 0 < k) (hkl : k ≤ l)
    (hlp : l ≤ p) (hn : p < n) :
    (((n+t : ℕ) : ℝ)^2-(k : ℝ)^2)*
      (targetAdjustedWeight p k n*D p l (n+t)-D p k (n+t)*targetAdjustedWeight p l n) =
    ((l : ℝ)^2-(k : ℝ)^2)*(targetAdjustedWeight p k n*D p l (n+t)) := by
  have h := target_adjusted_cross p k l n t hk (hkl.trans hlp) (lt_of_lt_of_le hk hkl) hlp hn
  unfold targetAdjustedWeight at h ⊢
  linear_combination -h

/-- Exact amount of relative growth above the initial ratio after clearing both quadratic factors. -/
theorem target_relative_order_gap (p k l n t : ℕ) (hk : 0 < k) (hkl : k ≤ l)
    (hlp : l ≤ p) (hn : p < n) :
    ((((n+t : ℕ) : ℝ)^2-(k : ℝ)^2)*((n : ℝ)^2-(l : ℝ)^2))*
      (D p k (n+t)*D p l n-D p k n*D p l (n+t)) =
    ((((n+t : ℕ) : ℝ)^2-(n : ℝ)^2)*((l : ℝ)^2-(k : ℝ)^2))*
      (D p k n*D p l (n+t)) := by
  have h := target_adjusted_cross p k l n t hk (hkl.trans hlp) (lt_of_lt_of_le hk hkl) hlp hn
  unfold targetAdjustedWeight at h
  linear_combination h

end Goodman
end
end
