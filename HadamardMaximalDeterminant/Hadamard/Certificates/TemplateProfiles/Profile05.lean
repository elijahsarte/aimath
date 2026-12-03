module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 2, 2, 2, 2, 2, 5, 5]; exact profile equation, no approximation.
def profileR09_05 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 3) (x8 : Fin 6) (x9 : Fin 6) : Prop :=
  3*840*225 - 4*225*(35 * (2 * ((x0).val : ℤ) - 1)^2 + 35 * (2 * ((x1).val : ℤ) - 1)^2 + 35 * (2 * ((x2).val : ℤ) - 1)^2 + 30 * (2 * ((x3).val : ℤ) - 2)^2 + 30 * (2 * ((x4).val : ℤ) - 2)^2 + 30 * (2 * ((x5).val : ℤ) - 2)^2 + 30 * (2 * ((x6).val : ℤ) - 2)^2 + 30 * (2 * ((x7).val : ℤ) - 2)^2 + 21 * (2 * ((x8).val : ℤ) - 5)^2 + 21 * (2 * ((x9).val : ℤ) - 5)^2) + 20*(35 * (2 * ((x0).val : ℤ) - 1) + 35 * (2 * ((x1).val : ℤ) - 1) + 35 * (2 * ((x2).val : ℤ) - 1) + 30 * (2 * ((x3).val : ℤ) - 2) + 30 * (2 * ((x4).val : ℤ) - 2) + 30 * (2 * ((x5).val : ℤ) - 2) + 30 * (2 * ((x6).val : ℤ) - 2) + 30 * (2 * ((x7).val : ℤ) - 2) + 21 * (2 * ((x8).val : ℤ) - 5) + 21 * (2 * ((x9).val : ℤ) - 5))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_05_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) : ∀ (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 3) (x8 : Fin 6) (x9 : Fin 6),
    profileR09_05 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 →
    (∑ i : Fin 1, (![1] : Fin 1 → ℤ) i * (![1] : Fin 1 → ℤ) i) % 3 = 0 := by
  unfold profileR09_05
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_05_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 3) (x4 : Fin 23 → Fin 3) (x5 : Fin 23 → Fin 3) (x6 : Fin 23 → Fin 3) (x7 : Fin 23 → Fin 3) (x8 : Fin 23 → Fin 6) (x9 : Fin 23 → Fin 6)
    (hp : ∀ j, profileR09_05 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j)) : False := by
  let f : Fin 23 → Fin 1 → ℤ := fun _j => ![1]
  have hm : ∀ i : Fin 1, (∑ j, f j i) = (![23] : Fin 1 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
  apply modular_moment_obstruction (![1] : Fin 1 → ℤ) (![23] : Fin 1 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_05_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j) (hp j)
  · decide +kernel

end Hadamard
