module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 2, 6, 6, 6]; exact profile equation, no approximation.
def profileR09_09 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 7) (x5 : Fin 7) (x6 : Fin 7) : Prop :=
  3*1848*729 - 4*729*(77 * (2 * ((x0).val : ℤ) - 1)^2 + 77 * (2 * ((x1).val : ℤ) - 1)^2 + 77 * (2 * ((x2).val : ℤ) - 1)^2 + 66 * (2 * ((x3).val : ℤ) - 2)^2 + 42 * (2 * ((x4).val : ℤ) - 6)^2 + 42 * (2 * ((x5).val : ℤ) - 6)^2 + 42 * (2 * ((x6).val : ℤ) - 6)^2) + 20*(77 * (2 * ((x0).val : ℤ) - 1) + 77 * (2 * ((x1).val : ℤ) - 1) + 77 * (2 * ((x2).val : ℤ) - 1) + 66 * (2 * ((x3).val : ℤ) - 2) + 42 * (2 * ((x4).val : ℤ) - 6) + 42 * (2 * ((x5).val : ℤ) - 6) + 42 * (2 * ((x6).val : ℤ) - 6))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_09_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 7) (x5 : Fin 7) (x6 : Fin 7),
    profileR09_09 x0 x1 x2 x3 x4 x5 x6 →
    (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 2)] : Fin 2 → ℤ) i) % 3 = 0 := by
  unfold profileR09_09
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_09_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 3) (x4 : Fin 23 → Fin 7) (x5 : Fin 23 → Fin 7) (x6 : Fin 23 → Fin 7)
    (hp : ∀ j, profileR09_09 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2)) = (-2 : ℤ)) : False := by
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2)]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -2] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -2] : Fin 2 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_09_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
  · decide +kernel

end Hadamard
