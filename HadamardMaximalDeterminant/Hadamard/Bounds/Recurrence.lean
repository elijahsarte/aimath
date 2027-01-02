module

public import Hadamard.Bounds.Arithmetic
@[expose] public section

namespace Hadamard

-- Scalar closure of the recurrence in Wojtas Theorem 1 / Ehlich Satz 2.1.
-- The positive-definite matrix-to-recurrence bridge is a separate open module target.
theorem wojtas_recurrence (a : ℕ → ℝ) (m b : ℝ) (hmb : 0 ≤ m-b)
    (hbase : a 0 ≤ m)
    (hstep : ∀ k : ℕ, a (k+1) ≤ (m-b)*a k + b*(m-b)^(k+1)) :
    ∀ k : ℕ, a k ≤ (m+(k:ℝ)*b)*(m-b)^k := by
  intro k
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    calc
      a (k+1) ≤ (m-b)*a k + b*(m-b)^(k+1) := hstep k
      _ ≤ (m-b)*((m+(k:ℝ)*b)*(m-b)^k) + b*(m-b)^(k+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hmb) le_rfl
      _ = (m+((k+1 : ℕ):ℝ)*b)*(m-b)^(k+1) := by
        push_cast
        rw [pow_succ]
        ring

end Hadamard
