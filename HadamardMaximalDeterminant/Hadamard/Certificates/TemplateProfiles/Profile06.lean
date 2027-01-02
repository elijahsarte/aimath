module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 2, 2, 2, 2, 3, 9]; exact profile equation, no approximation.
def profileR09_06 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10) : Prop :=
  3*672*225 - 4*225*(28 * (2 * ((x0).val : ℤ) - 1)^2 + 28 * (2 * ((x1).val : ℤ) - 1)^2 + 28 * (2 * ((x2).val : ℤ) - 1)^2 + 24 * (2 * ((x3).val : ℤ) - 2)^2 + 24 * (2 * ((x4).val : ℤ) - 2)^2 + 24 * (2 * ((x5).val : ℤ) - 2)^2 + 24 * (2 * ((x6).val : ℤ) - 2)^2 + 21 * (2 * ((x7).val : ℤ) - 3)^2 + 12 * (2 * ((x8).val : ℤ) - 9)^2) + 20*(28 * (2 * ((x0).val : ℤ) - 1) + 28 * (2 * ((x1).val : ℤ) - 1) + 28 * (2 * ((x2).val : ℤ) - 1) + 24 * (2 * ((x3).val : ℤ) - 2) + 24 * (2 * ((x4).val : ℤ) - 2) + 24 * (2 * ((x5).val : ℤ) - 2) + 24 * (2 * ((x6).val : ℤ) - 2) + 21 * (2 * ((x7).val : ℤ) - 3) + 12 * (2 * ((x8).val : ℤ) - 9))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_06_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) : ∀ (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10),
    profileR09_06 x0 x1 x2 x3 x4 x5 x6 x7 x8 →
    (∑ i : Fin 5, (![2, 1, 1, 1, 1] : Fin 5 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x4).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 2)] : Fin 5 → ℤ) i) % 3 = 0 := by
  unfold profileR09_06
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_06_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 3) (x4 : Fin 23 → Fin 3) (x5 : Fin 23 → Fin 3) (x6 : Fin 23 → Fin 3) (x7 : Fin 23 → Fin 4) (x8 : Fin 23 → Fin 10)
    (hp : ∀ j, profileR09_06 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h4 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 2)) = (-2 : ℤ)) : False := by
  let f : Fin 23 → Fin 5 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 2)]
  have hm : ∀ i : Fin 5, (∑ j, f j i) = (![23, -2, -2, -2, -2] : Fin 5 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
    · simpa [f] using h4
  apply modular_moment_obstruction (![2, 1, 1, 1, 1] : Fin 5 → ℤ) (![23, -2, -2, -2, -2] : Fin 5 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_06_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
  · decide +kernel

end Hadamard
