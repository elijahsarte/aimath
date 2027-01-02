module

public import Goodman.Core

@[expose] public section
noncomputable section

namespace Goodman

/-- The extremal map in Goodman's original construction. -/
def koebe (z : ℂ) : ℂ := z / (1-z)^2

theorem koebe_denominator_ne {z : ℂ} (hz : z ∈ disk) : 1-z ≠ 0 := by
  intro h
  have he : z = 1 := by linear_combination -h
  have hn : ‖z‖ < 1 := hz
  exact (lt_irrefl (1 : ℝ)) (by simpa only [he, norm_one] using hn)

/-- Algebraic proof of injectivity on the entire disk, not just the real axis. -/
theorem koebe_injOn : Set.InjOn koebe disk := by
  intro x hx y hy hxy
  have hxD := koebe_denominator_ne hx
  have hyD := koebe_denominator_ne hy
  have hcross : x*(1-y)^2 = y*(1-x)^2 := by
    unfold koebe at hxy
    exact (div_eq_div_iff (pow_ne_zero _ hxD) (pow_ne_zero _ hyD)).mp hxy
  have hf : (x-y)*(1-x*y) = 0 := by linear_combination hcross
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · have hprod : x*y = 1 := by linear_combination -h
    have hxN : ‖x‖ < 1 := hx
    have hyN : ‖y‖ < 1 := hy
    have hlt : ‖x‖*‖y‖ < 1 := by
      calc
        _ ≤ 1*‖y‖ := mul_le_mul_of_nonneg_right hxN.le (norm_nonneg _)
        _ < 1 := by simpa only [one_mul] using hyN
    exact ((lt_irrefl (1 : ℝ)) (by simpa only [← norm_mul, hprod, norm_one] using hlt)).elim

theorem koebe_atMostValent : AtMostValent 1 koebe :=
  atMostValent_one_of_injOn koebe_injOn

end Goodman
end
end
