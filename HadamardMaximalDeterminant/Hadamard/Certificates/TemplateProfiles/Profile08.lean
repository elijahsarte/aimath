module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 2, 3, 5, 5, 5]; exact profile equation, no approximation.
def profileR09_08 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Prop :=
  3*3360*1125 - 4*1125*(140 * (2 * ((x0).val : ℤ) - 1)^2 + 140 * (2 * ((x1).val : ℤ) - 1)^2 + 140 * (2 * ((x2).val : ℤ) - 1)^2 + 120 * (2 * ((x3).val : ℤ) - 2)^2 + 105 * (2 * ((x4).val : ℤ) - 3)^2 + 84 * (2 * ((x5).val : ℤ) - 5)^2 + 84 * (2 * ((x6).val : ℤ) - 5)^2 + 84 * (2 * ((x7).val : ℤ) - 5)^2) + 20*(140 * (2 * ((x0).val : ℤ) - 1) + 140 * (2 * ((x1).val : ℤ) - 1) + 140 * (2 * ((x2).val : ℤ) - 1) + 120 * (2 * ((x3).val : ℤ) - 2) + 105 * (2 * ((x4).val : ℤ) - 3) + 84 * (2 * ((x5).val : ℤ) - 5) + 84 * (2 * ((x6).val : ℤ) - 5) + 84 * (2 * ((x7).val : ℤ) - 5))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_08_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) : ∀ (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6),
    profileR09_08 x0 x1 x2 x3 x4 x5 x6 x7 →
    (∑ i : Fin 6, (![2, 1, 2, 1, 1, 1] : Fin 6 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x4).val : ℤ) - 3), (2 * ((x0).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x7).val : ℤ) - 5)] : Fin 6 → ℤ) i) % 3 = 0 := by
  unfold profileR09_08
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_08_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 3) (x4 : Fin 23 → Fin 4) (x5 : Fin 23 → Fin 6) (x6 : Fin 23 → Fin 6) (x7 : Fin 23 → Fin 6)
    (hp : ∀ j, profileR09_08 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 3)) = (-3 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h4 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h5 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5)) = (-5 : ℤ)) : False := by
  let f : Fin 23 → Fin 6 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 3), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5)]
  have hm : ∀ i : Fin 6, (∑ j, f j i) = (![23, -2, -3, -5, -5, -5] : Fin 6 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
    · simpa [f] using h4
    · simpa [f] using h5
  apply modular_moment_obstruction (![2, 1, 2, 1, 1, 1] : Fin 6 → ℤ) (![23, -2, -3, -5, -5, -5] : Fin 6 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_08_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
  · decide +kernel

end Hadamard
