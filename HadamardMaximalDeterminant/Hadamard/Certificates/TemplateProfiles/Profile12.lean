module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 5, 5, 5, 5]; exact profile equation, no approximation.
def profileR09_12 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Prop :=
  3*120*45 - 4*45*(5 * (2 * ((x0).val : ℤ) - 1)^2 + 5 * (2 * ((x1).val : ℤ) - 1)^2 + 5 * (2 * ((x2).val : ℤ) - 1)^2 + 3 * (2 * ((x3).val : ℤ) - 5)^2 + 3 * (2 * ((x4).val : ℤ) - 5)^2 + 3 * (2 * ((x5).val : ℤ) - 5)^2 + 3 * (2 * ((x6).val : ℤ) - 5)^2) + 20*(5 * (2 * ((x0).val : ℤ) - 1) + 5 * (2 * ((x1).val : ℤ) - 1) + 5 * (2 * ((x2).val : ℤ) - 1) + 3 * (2 * ((x3).val : ℤ) - 5) + 3 * (2 * ((x4).val : ℤ) - 5) + 3 * (2 * ((x5).val : ℤ) - 5) + 3 * (2 * ((x6).val : ℤ) - 5))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_12_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6),
    profileR09_12 x0 x1 x2 x3 x4 x5 x6 →
    (∑ i : Fin 5, (![2, 1, 1, 1, 1] : Fin 5 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x4).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 5)] : Fin 5 → ℤ) i) % 3 = 0 := by
  unfold profileR09_12
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_12_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 6) (x4 : Fin 23 → Fin 6) (x5 : Fin 23 → Fin 6) (x6 : Fin 23 → Fin 6)
    (hp : ∀ j, profileR09_12 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h4 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)) = (-5 : ℤ)) : False := by
  let f : Fin 23 → Fin 5 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)]
  have hm : ∀ i : Fin 5, (∑ j, f j i) = (![23, -5, -5, -5, -5] : Fin 5 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
    · simpa [f] using h4
  apply modular_moment_obstruction (![2, 1, 1, 1, 1] : Fin 5 → ℤ) (![23, -5, -5, -5, -5] : Fin 5 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_12_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
  · decide +kernel

end Hadamard
