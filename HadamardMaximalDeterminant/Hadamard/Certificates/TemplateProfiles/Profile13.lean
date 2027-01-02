module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [2, 2, 2, 3, 3, 3, 3, 5]; exact profile equation, no approximation.
def profileR09_13 (x0 : Fin 3) (x1 : Fin 3) (x2 : Fin 3) (x3 : Fin 4) (x4 : Fin 4) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) : Prop :=
  3*1120*320 - 4*320*(40 * (2 * ((x0).val : ℤ) - 2)^2 + 40 * (2 * ((x1).val : ℤ) - 2)^2 + 40 * (2 * ((x2).val : ℤ) - 2)^2 + 35 * (2 * ((x3).val : ℤ) - 3)^2 + 35 * (2 * ((x4).val : ℤ) - 3)^2 + 35 * (2 * ((x5).val : ℤ) - 3)^2 + 35 * (2 * ((x6).val : ℤ) - 3)^2 + 28 * (2 * ((x7).val : ℤ) - 5)^2) + 20*(40 * (2 * ((x0).val : ℤ) - 2) + 40 * (2 * ((x1).val : ℤ) - 2) + 40 * (2 * ((x2).val : ℤ) - 2) + 35 * (2 * ((x3).val : ℤ) - 3) + 35 * (2 * ((x4).val : ℤ) - 3) + 35 * (2 * ((x5).val : ℤ) - 3) + 35 * (2 * ((x6).val : ℤ) - 3) + 28 * (2 * ((x7).val : ℤ) - 5))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_13_modular (x0 : Fin 3) (x1 : Fin 3) (x2 : Fin 3) (x3 : Fin 4) : ∀ (x4 : Fin 4) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6),
    profileR09_13 x0 x1 x2 x3 x4 x5 x6 x7 →
    (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * (![(2 * ((x0).val : ℤ) - 2) ^ 2, (2 * ((x0).val : ℤ) - 2) * (2 * ((x1).val : ℤ) - 2)] : Fin 2 → ℤ) i) % 3 = 0 := by
  unfold profileR09_13
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_13_no_moments (x0 : Fin 23 → Fin 3) (x1 : Fin 23 → Fin 3) (x2 : Fin 23 → Fin 3) (x3 : Fin 23 → Fin 4) (x4 : Fin 23 → Fin 4) (x5 : Fin 23 → Fin 4) (x6 : Fin 23 → Fin 4) (x7 : Fin 23 → Fin 6)
    (hp : ∀ j, profileR09_13 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j))
    (h0 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 2) ^ 2) = (52 : ℤ))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 2) * (2 * ((x1 j).val : ℤ) - 2)) = (-4 : ℤ)) : False := by
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![(2 * ((x0 j).val : ℤ) - 2) ^ 2, (2 * ((x0 j).val : ℤ) - 2) * (2 * ((x1 j).val : ℤ) - 2)]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![52, -4] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · simpa [f] using h0
    · simpa [f] using h1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![52, -4] : Fin 2 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_13_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
  · decide +kernel

end Hadamard
