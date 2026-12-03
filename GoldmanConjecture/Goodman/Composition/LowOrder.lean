module

public import Goodman.Algebra.Transfer

@[expose] public section
noncomputable section

namespace Goodman

/-- Exact elimination for P(φ), deg P ≤ 2, with φ=z+c₂z²+c₃z³+… . -/
theorem quadratic_transfer3 (a d c2 c3 : ℂ) :
    a*c3 + 2*d*c2 = (c3-2*c2^2)*a + 2*c2*(a*c2+d) := by ring

theorem quadratic_transfer4 (a d c2 c3 c4 : ℂ) :
    a*c4 + d*(2*c3+c2^2) =
      (c4-2*c2*c3-c2^3)*a + (2*c3+c2^2)*(a*c2+d) := by ring

/-- Exact elimination for P(φ), deg P ≤ 3. -/
theorem cubic_transfer4 (a d e c2 c3 c4 : ℂ) :
    a*c4+d*(2*c3+c2^2)+3*e*c2 =
      (c4-5*c2*c3+5*c2^3)*a +
      (2*c3-5*c2^2)*(a*c2+d)+3*c2*(a*c3+2*d*c2+e) := by ring

/-- The 1978 low-order estimate, conditional on explicitly stated classical
    univalent coefficient facts. No analytic facts are introduced as axioms. -/
theorem quadratic_row3 (c2 c3 : ℂ) (h2 : ‖c2‖ ≤ 2)
    (hA : ‖c3-c2^2‖ ≤ 1) : ‖c3-2*c2^2‖ ≤ 5 := by
  have hn : ‖c2‖^2 ≤ 4 := by nlinarith [norm_nonneg c2]
  calc
    ‖c3-2*c2^2‖ = ‖(c3-c2^2)-c2^2‖ := by
      have he : c3-2*c2^2 = (c3-c2^2)-c2^2 := by ring
      rw [he]
    _ ≤ ‖c3-c2^2‖+‖c2^2‖ := norm_sub_le _ _
    _ ≤ 5 := by rw [norm_pow]; linarith

theorem quadratic_bound3 (a d c2 c3 : ℂ) (h2 : ‖c2‖ ≤ 2)
    (hA : ‖c3-c2^2‖ ≤ 1) :
    ‖a*c3+2*d*c2‖ ≤ 5*‖a‖+4*‖a*c2+d‖ := by
  have hE := quadratic_row3 c2 c3 h2 hA
  have hB : ‖(2 : ℂ)*c2‖ ≤ 4 := by
    rw [norm_mul]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwo]
    linarith
  rw [quadratic_transfer3 a d c2 c3]
  calc
    ‖(c3-2*c2^2)*a+2*c2*(a*c2+d)‖ ≤
        ‖(c3-2*c2^2)*a‖+‖2*c2*(a*c2+d)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul (c3-2*c2^2) a, norm_mul (2*c2) (a*c2+d)]
      exact add_le_add (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

/-- A sharper sufficient region for the p=2, n=4 coefficient row. This is
    not asserted for every univalent function. It couples phase information
    through the norm of 2*c3+c2² instead of treating all coefficients separately. -/
theorem quadratic_row4_region (c2 c3 c4 : ℂ)
    (h : ‖c4‖ + ‖c2‖*‖2*c3+c2^2‖ ≤ 16) :
    ‖c4-2*c2*c3-c2^3‖ ≤ 16 := by
  calc
    ‖c4-2*c2*c3-c2^3‖ = ‖c4-c2*(2*c3+c2^2)‖ := by congr 1; ring
    _ ≤ ‖c4‖ + ‖c2*(2*c3+c2^2)‖ := norm_sub_le _ _
    _ ≤ 16 := by rwa [norm_mul]

end Goodman

end
end
