module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 6]; exact profile equation, no approximation.
def profileR09_04 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 3) (x8 : Fin 3) (x9 : Fin 3) (x10 : Fin 7) : Prop :=
  3*1848*441 - 4*441*(77 * (2 * ((x0).val : ℤ) - 1)^2 + 77 * (2 * ((x1).val : ℤ) - 1)^2 + 77 * (2 * ((x2).val : ℤ) - 1)^2 + 66 * (2 * ((x3).val : ℤ) - 2)^2 + 66 * (2 * ((x4).val : ℤ) - 2)^2 + 66 * (2 * ((x5).val : ℤ) - 2)^2 + 66 * (2 * ((x6).val : ℤ) - 2)^2 + 66 * (2 * ((x7).val : ℤ) - 2)^2 + 66 * (2 * ((x8).val : ℤ) - 2)^2 + 66 * (2 * ((x9).val : ℤ) - 2)^2 + 42 * (2 * ((x10).val : ℤ) - 6)^2) + 20*(77 * (2 * ((x0).val : ℤ) - 1) + 77 * (2 * ((x1).val : ℤ) - 1) + 77 * (2 * ((x2).val : ℤ) - 1) + 66 * (2 * ((x3).val : ℤ) - 2) + 66 * (2 * ((x4).val : ℤ) - 2) + 66 * (2 * ((x5).val : ℤ) - 2) + 66 * (2 * ((x6).val : ℤ) - 2) + 66 * (2 * ((x7).val : ℤ) - 2) + 66 * (2 * ((x8).val : ℤ) - 2) + 66 * (2 * ((x9).val : ℤ) - 2) + 42 * (2 * ((x10).val : ℤ) - 6))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_04_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) : ∀ (x6 : Fin 3) (x7 : Fin 3) (x8 : Fin 3) (x9 : Fin 3) (x10 : Fin 7),
    profileR09_04 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 →
    (∑ i : Fin 9, (![1, 2, 2, 2, 2, 2, 2, 2, 1] : Fin 9 → ℤ) i * (![1, (2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x4).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x7).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x8).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x9).val : ℤ) - 2), (2 * ((x0).val : ℤ) - 1) * (2 * ((x10).val : ℤ) - 6)] : Fin 9 → ℤ) i) % 3 = 0 := by
  unfold profileR09_04
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;> fin_cases x5 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_04_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 3) (x4 : Fin 23 → Fin 3) (x5 : Fin 23 → Fin 3) (x6 : Fin 23 → Fin 3) (x7 : Fin 23 → Fin 3) (x8 : Fin 23 → Fin 3) (x9 : Fin 23 → Fin 3) (x10 : Fin 23 → Fin 7)
    (hp : ∀ j, profileR09_04 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j) (x10 j))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h4 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h5 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h6 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x8 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h7 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x9 j).val : ℤ) - 2)) = (-2 : ℤ))
    (h8 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x10 j).val : ℤ) - 6)) = (-6 : ℤ)) : False := by
  let f : Fin 23 → Fin 9 → ℤ := fun j => ![1, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x4 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x8 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x9 j).val : ℤ) - 2), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x10 j).val : ℤ) - 6)]
  have hm : ∀ i : Fin 9, (∑ j, f j i) = (![23, -2, -2, -2, -2, -2, -2, -2, -6] : Fin 9 → ℤ) i := by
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
  apply modular_moment_obstruction (![1, 2, 2, 2, 2, 2, 2, 2, 1] : Fin 9 → ℤ) (![23, -2, -2, -2, -2, -2, -2, -2, -6] : Fin 9 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_04_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j) (x10 j) (hp j)
  · decide +kernel

end Hadamard
