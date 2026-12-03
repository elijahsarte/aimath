module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [2, 2, 5, 5, 9]; exact profile equation, no approximation.
def profileR09_15 (x0 : Fin 3) (x1 : Fin 3) (x2 : Fin 6) (x3 : Fin 6) (x4 : Fin 10) : Prop :=
  3*280*125 - 4*125*(10 * (2 * ((x0).val : ℤ) - 2)^2 + 10 * (2 * ((x1).val : ℤ) - 2)^2 + 7 * (2 * ((x2).val : ℤ) - 5)^2 + 7 * (2 * ((x3).val : ℤ) - 5)^2 + 5 * (2 * ((x4).val : ℤ) - 9)^2) + 20*(10 * (2 * ((x0).val : ℤ) - 2) + 10 * (2 * ((x1).val : ℤ) - 2) + 7 * (2 * ((x2).val : ℤ) - 5) + 7 * (2 * ((x3).val : ℤ) - 5) + 5 * (2 * ((x4).val : ℤ) - 9))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_15_modular (x0 : Fin 3) : ∀ (x1 : Fin 3) (x2 : Fin 6) (x3 : Fin 6) (x4 : Fin 10),
    profileR09_15 x0 x1 x2 x3 x4 →
    (∑ i : Fin 9, (![1, 2, 2, 1, 2, 1, 2, 1, 1] : Fin 9 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 2) ^ 2, (2 * ((x0).val : ℤ) - 2) * (2 * ((x1).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 2) * (2 * ((x3).val : ℤ) - 5), (2 * ((x1).val : ℤ) - 2) ^ 2, (2 * ((x1).val : ℤ) - 2) * (2 * ((x2).val : ℤ) - 5), (2 * ((x2).val : ℤ) - 5) ^ 2, (2 * ((x2).val : ℤ) - 5) * (2 * ((x4).val : ℤ) - 9), (2 * ((x3).val : ℤ) - 5) * (2 * ((x4).val : ℤ) - 9)] : Fin 9 → ℤ) i) % 3 = 0 := by
  unfold profileR09_15
  fin_cases x0 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_15_no_moments (x0 : Fin 23 → Fin 3) (x1 : Fin 23 → Fin 3) (x2 : Fin 23 → Fin 6) (x3 : Fin 23 → Fin 6) (x4 : Fin 23 → Fin 10)
    (hp : ∀ j, profileR09_15 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 2) ^ 2) = (52 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 2) * (2 * ((x1 j).val : ℤ) - 2)) = (-4 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 2) * (2 * ((x3 j).val : ℤ) - 5)) = (-10 : ℤ))
    (h4 : (∑ j : Fin 23, (2 * ((x1 j).val : ℤ) - 2) ^ 2) = (52 : ℤ))
    (h5 : (∑ j : Fin 23, (2 * ((x1 j).val : ℤ) - 2) * (2 * ((x2 j).val : ℤ) - 5)) = (-10 : ℤ))
    (h6 : (∑ j : Fin 23, (2 * ((x2 j).val : ℤ) - 5) ^ 2) = (175 : ℤ))
    (h7 : (∑ j : Fin 23, (2 * ((x2 j).val : ℤ) - 5) * (2 * ((x4 j).val : ℤ) - 9)) = (-45 : ℤ))
    (h8 : (∑ j : Fin 23, (2 * ((x3 j).val : ℤ) - 5) * (2 * ((x4 j).val : ℤ) - 9)) = (-45 : ℤ)) : False := by
  let f : Fin 23 → Fin 9 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 2) ^ 2, (2 * ((x0 j).val : ℤ) - 2) * (2 * ((x1 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 2) * (2 * ((x3 j).val : ℤ) - 5), (2 * ((x1 j).val : ℤ) - 2) ^ 2, (2 * ((x1 j).val : ℤ) - 2) * (2 * ((x2 j).val : ℤ) - 5), (2 * ((x2 j).val : ℤ) - 5) ^ 2, (2 * ((x2 j).val : ℤ) - 5) * (2 * ((x4 j).val : ℤ) - 9), (2 * ((x3 j).val : ℤ) - 5) * (2 * ((x4 j).val : ℤ) - 9)]
  have hm : ∀ i : Fin 9, (∑ j, f j i) = (![23, 52, -4, -10, 52, -10, 175, -45, -45] : Fin 9 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
    · simpa [f] using h4
    · simpa [f] using h5
    · simpa [f] using h6
    · simpa [f] using h7
    · simpa [f] using h8
  apply modular_moment_obstruction (![1, 2, 2, 1, 2, 1, 2, 1, 1] : Fin 9 → ℤ) (![23, 52, -4, -10, 52, -10, 175, -45, -45] : Fin 9 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_15_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (hp j)
  · decide +kernel

end Hadamard
