module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 4, 4, 4, 8]; exact profile equation, no approximation.
def profileR09_11 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 9) : Prop :=
  3*936*363 - 4*363*(39 * (2 * ((x0).val : ℤ) - 1)^2 + 39 * (2 * ((x1).val : ℤ) - 1)^2 + 39 * (2 * ((x2).val : ℤ) - 1)^2 + 26 * (2 * ((x3).val : ℤ) - 4)^2 + 26 * (2 * ((x4).val : ℤ) - 4)^2 + 26 * (2 * ((x5).val : ℤ) - 4)^2 + 18 * (2 * ((x6).val : ℤ) - 8)^2) + 20*(39 * (2 * ((x0).val : ℤ) - 1) + 39 * (2 * ((x1).val : ℤ) - 1) + 39 * (2 * ((x2).val : ℤ) - 1) + 26 * (2 * ((x3).val : ℤ) - 4) + 26 * (2 * ((x4).val : ℤ) - 4) + 26 * (2 * ((x5).val : ℤ) - 4) + 18 * (2 * ((x6).val : ℤ) - 8))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_11_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 9),
    profileR09_11 x0 x1 x2 x3 x4 x5 x6 →
    (∑ i : Fin 4, (![2, 2, 1, 1] : Fin 4 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 4), (2 * ((x0).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 8), (2 * ((x3).val : ℤ) - 4) * (2 * ((x6).val : ℤ) - 8)] : Fin 4 → ℤ) i) % 3 = 0 := by
  unfold profileR09_11
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_11_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 5) (x4 : Fin 23 → Fin 5) (x5 : Fin 23 → Fin 5) (x6 : Fin 23 → Fin 9)
    (hp : ∀ j, profileR09_11 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 4)) = (-4 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 8)) = (-8 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x3 j).val : ℤ) - 4) * (2 * ((x6 j).val : ℤ) - 8)) = (-32 : ℤ)) : False := by
  let f : Fin 23 → Fin 4 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 4), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 8), (2 * ((x3 j).val : ℤ) - 4) * (2 * ((x6 j).val : ℤ) - 8)]
  have hm : ∀ i : Fin 4, (∑ j, f j i) = (![23, -4, -8, -32] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num [f]
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
  apply modular_moment_obstruction (![2, 2, 1, 1] : Fin 4 → ℤ) (![23, -4, -8, -32] : Fin 4 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_11_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
  · decide +kernel

end Hadamard
