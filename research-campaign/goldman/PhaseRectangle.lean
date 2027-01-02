import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/- OpenAI Codex. Simultaneous lower bounds for one complex linear factor. -/
namespace GoodmanResearch

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def rectangleBound (l u a b low floor : K) :=
  max 0 (l^2 + a^2 * low^2 + 2 * (if floor < 0 then u*b else l*a) * floor)

/-- x and y are the real and imaginary parts. The enclosure holds for
every choice of slope t and real center c in the given intervals. -/
theorem rectangle_valid {l u a b low floor x y t c : K}
    (hl : 0 ≤ l) (hlc : l ≤ c) (hcu : c ≤ u)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hr : low^2 ≤ x^2+y^2) (hf : floor ≤ x) :
    rectangleBound l u a b low floor ≤ (c+t*x)^2 + (t*y)^2 := by
  have hc := hl.trans hlc
  have ht := ha.trans hat
  have hct := mul_nonneg hc ht
  have cross : (if floor < 0 then u*b else l*a)*floor ≤ c*t*x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hf hct)
    split
    · next h => exact mul_le_mul_of_nonpos_right (mul_le_mul hcu htb ht (hc.trans hcu)) h.le
    · next h => exact mul_le_mul_of_nonneg_right (mul_le_mul hlc hat ha hc) (le_of_not_gt h)
  apply max_le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ c^2 + t^2*(x^2+y^2) + 2*(c*t*x) := by
      rw [mul_assoc (2 : K)]
      exact add_le_add (add_le_add (pow_le_pow_left₀ hl hlc 2)
        (mul_le_mul (pow_le_pow_left₀ ha hat 2) hr (sq_nonneg _) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left cross (by exact zero_le_two))
    _ = _ := by ring

#print axioms rectangle_valid
end GoodmanResearch
