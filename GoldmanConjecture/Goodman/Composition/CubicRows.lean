module

public import Goodman.Composition.LowOrder

@[expose] public section
noncomputable section

namespace Goodman

/-- Lyzzaik–Styer (1978), p=3,n=4 first row, conditional on the
    classical analytic univalent coefficient inequalities. -/
theorem cubic_row4_first (c2 c3 c4 : ℂ) (h2 : ‖c2‖ ≤ 2)
    (hA : ‖c3-c2^2‖ ≤ 1) (h4 : ‖c4‖ ≤ 4) :
    ‖c4-5*c2*c3+5*c2^3‖ ≤ 14 := by
  have he : c4-5*c2*c3+5*c2^3 = c4-5*c2*(c3-c2^2) := by ring
  have hprod : ‖c2‖ * ‖c3-c2^2‖ ≤ 2 := by
    calc
      _ ≤ 2 * ‖c3-c2^2‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ 2 := by linarith
  rw [he]
  calc
    _ ≤ ‖c4‖ + ‖5*c2*(c3-c2^2)‖ := norm_sub_le _ _
    _ = ‖c4‖ + 5 * (‖c2‖ * ‖c3-c2^2‖) := by
      rw [norm_mul, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
      ring
    _ ≤ 14 := by linarith

/-- The second row benefits from the same coupled estimate. -/
theorem cubic_row4_second (c2 c3 : ℂ) (h2 : ‖c2‖ ≤ 2)
    (hA : ‖c3-c2^2‖ ≤ 1) : ‖2*c3-5*c2^2‖ ≤ 14 := by
  have he : 2*c3-5*c2^2 = 2*(c3-c2^2)-3*c2^2 := by ring
  have hsq : ‖c2‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg c2]
  rw [he]
  calc
    _ ≤ ‖2*(c3-c2^2)‖ + ‖3*c2^2‖ := norm_sub_le _ _
    _ = 2*‖c3-c2^2‖ + 3*‖c2‖^2 := by
      rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show ‖(3 : ℂ)‖ = 3 by norm_num]
    _ ≤ 14 := by linarith

/-- The third row is controlled by the second Taylor coefficient. -/
theorem cubic_row4_third (c2 : ℂ) (h2 : ‖c2‖ ≤ 2) : ‖3*c2‖ ≤ 6 := by
  rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
  linarith

end Goodman
end
end
