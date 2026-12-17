import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/- OpenAI Codex. Algebraic core of the double-zero Schwarz–Pick cap. -/
namespace BlochResearch

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem double_zero_cap {r t : K} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (2*r*t + r^2*(1-t^2)/(1-r^2))/(1-r^4*t^2) ≤ 2*r/(1-r^4) := by
  have h2 := pow_lt_one₀ hr hr' (by decide : (2:ℕ) ≠ 0)
  have h3 := pow_lt_one₀ hr hr' (by decide : (3:ℕ) ≠ 0)
  have h4 := pow_lt_one₀ hr hr' (by decide : (4:ℕ) ≠ 0)
  have hp : r^4*t^2 < 1 := by
    apply lt_of_le_of_lt _ h4
    exact mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ ht ht')
  apply (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr h4)).mpr
  have eq : (1-r^4) = (1-r^2)*(1+r^2) := by ring
  rw [eq, ← mul_assoc, add_mul,div_mul_cancel₀ _ (sub_pos.mpr h2).ne']
  apply sub_nonneg.mp
  have h := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr ht'))
    (add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht') (add_nonneg
        (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr h3.le)))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht)
        (sub_nonneg.mpr hr'.le)) (sub_nonneg.mpr h3.le)))
  convert h using 1
  ring

#print axioms double_zero_cap
end BlochResearch
