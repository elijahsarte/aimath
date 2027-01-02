module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 1, 1, 1, 3, 3, 11]; exact profile equation, no approximation.
def profileR09_01 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 4) (x7 : Fin 4) (x8 : Fin 12) : Prop :=
  3*192*75 - 4*75*(8 * (2 * ((x0).val : ℤ) - 1)^2 + 8 * (2 * ((x1).val : ℤ) - 1)^2 + 8 * (2 * ((x2).val : ℤ) - 1)^2 + 8 * (2 * ((x3).val : ℤ) - 1)^2 + 8 * (2 * ((x4).val : ℤ) - 1)^2 + 8 * (2 * ((x5).val : ℤ) - 1)^2 + 6 * (2 * ((x6).val : ℤ) - 3)^2 + 6 * (2 * ((x7).val : ℤ) - 3)^2 + 3 * (2 * ((x8).val : ℤ) - 11)^2) + 20*(8 * (2 * ((x0).val : ℤ) - 1) + 8 * (2 * ((x1).val : ℤ) - 1) + 8 * (2 * ((x2).val : ℤ) - 1) + 8 * (2 * ((x3).val : ℤ) - 1) + 8 * (2 * ((x4).val : ℤ) - 1) + 8 * (2 * ((x5).val : ℤ) - 1) + 6 * (2 * ((x6).val : ℤ) - 3) + 6 * (2 * ((x7).val : ℤ) - 3) + 3 * (2 * ((x8).val : ℤ) - 11))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_01_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) : ∀ (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 4) (x7 : Fin 4) (x8 : Fin 12),
    profileR09_01 x0 x1 x2 x3 x4 x5 x6 x7 x8 →
    (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x8).val : ℤ) - 11)] : Fin 2 → ℤ) i) % 3 = 0 := by
  unfold profileR09_01
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_01_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 2) (x4 : Fin 23 → Fin 2) (x5 : Fin 23 → Fin 2) (x6 : Fin 23 → Fin 4) (x7 : Fin 23 → Fin 4) (x8 : Fin 23 → Fin 12)
    (hp : ∀ j, profileR09_01 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x8 j).val : ℤ) - 11)) = (-11 : ℤ)) : False := by
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x8 j).val : ℤ) - 11)]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -11] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -11] : Fin 2 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_01_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
  · decide +kernel

end Hadamard
