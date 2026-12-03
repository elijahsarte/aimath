module

public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Block sizes [1, 1, 1, 1, 4, 5, 5, 5]; exact profile equation, no approximation.
def profileR09_03 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Prop :=
  3*360*125 - 4*125*(15 * (2 * ((x0).val : ℤ) - 1)^2 + 15 * (2 * ((x1).val : ℤ) - 1)^2 + 15 * (2 * ((x2).val : ℤ) - 1)^2 + 15 * (2 * ((x3).val : ℤ) - 1)^2 + 10 * (2 * ((x4).val : ℤ) - 4)^2 + 9 * (2 * ((x5).val : ℤ) - 5)^2 + 9 * (2 * ((x6).val : ℤ) - 5)^2 + 9 * (2 * ((x7).val : ℤ) - 5)^2) + 20*(15 * (2 * ((x0).val : ℤ) - 1) + 15 * (2 * ((x1).val : ℤ) - 1) + 15 * (2 * ((x2).val : ℤ) - 1) + 15 * (2 * ((x3).val : ℤ) - 1) + 10 * (2 * ((x4).val : ℤ) - 4) + 9 * (2 * ((x5).val : ℤ) - 5) + 9 * (2 * ((x6).val : ℤ) - 5) + 9 * (2 * ((x7).val : ℤ) - 5))^2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profileR09_03_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) : ∀ (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6),
    profileR09_03 x0 x1 x2 x3 x4 x5 x6 x7 →
    (∑ i : Fin 17, (![2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 17 → ℤ) i * (![(2 * ((x0).val : ℤ) - 1) * (2 * ((x3).val : ℤ) - 1), (2 * ((x0).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 5), (2 * ((x0).val : ℤ) - 1) * (2 * ((x7).val : ℤ) - 5), (2 * ((x1).val : ℤ) - 1) * (2 * ((x2).val : ℤ) - 1), (2 * ((x1).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 5), (2 * ((x1).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 5), (2 * ((x1).val : ℤ) - 1) * (2 * ((x7).val : ℤ) - 5), (2 * ((x2).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 5), (2 * ((x2).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 5), (2 * ((x2).val : ℤ) - 1) * (2 * ((x7).val : ℤ) - 5), (2 * ((x3).val : ℤ) - 1) * (2 * ((x5).val : ℤ) - 5), (2 * ((x3).val : ℤ) - 1) * (2 * ((x6).val : ℤ) - 5), (2 * ((x3).val : ℤ) - 1) * (2 * ((x7).val : ℤ) - 5), (2 * ((x5).val : ℤ) - 5) ^ 2, (2 * ((x6).val : ℤ) - 5) ^ 2, (2 * ((x7).val : ℤ) - 5) ^ 2] : Fin 17 → ℤ) i) % 3 = 0 := by
  unfold profileR09_03
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

-- Conditional scalar exclusion: the remaining matrix-to-profile bridge
-- must supply the exact profile equation and these selected moments.
theorem profileR09_03_no_moments (x0 : Fin 23 → Fin 2) (x1 : Fin 23 → Fin 2) (x2 : Fin 23 → Fin 2) (x3 : Fin 23 → Fin 2) (x4 : Fin 23 → Fin 5) (x5 : Fin 23 → Fin 6) (x6 : Fin 23 → Fin 6) (x7 : Fin 23 → Fin 6)
    (hp : ∀ j, profileR09_03 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j))
    (h0 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 1)) = (-1 : ℤ))
    (h1 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h2 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h3 : (∑ j : Fin 23, (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h4 : (∑ j : Fin 23, (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x2 j).val : ℤ) - 1)) = (-1 : ℤ))
    (h5 : (∑ j : Fin 23, (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h6 : (∑ j : Fin 23, (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h7 : (∑ j : Fin 23, (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h8 : (∑ j : Fin 23, (2 * ((x2 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h9 : (∑ j : Fin 23, (2 * ((x2 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h10 : (∑ j : Fin 23, (2 * ((x2 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h11 : (∑ j : Fin 23, (2 * ((x3 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h12 : (∑ j : Fin 23, (2 * ((x3 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h13 : (∑ j : Fin 23, (2 * ((x3 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5)) = (-5 : ℤ))
    (h14 : (∑ j : Fin 23, (2 * ((x5 j).val : ℤ) - 5) ^ 2) = (175 : ℤ))
    (h15 : (∑ j : Fin 23, (2 * ((x6 j).val : ℤ) - 5) ^ 2) = (175 : ℤ))
    (h16 : (∑ j : Fin 23, (2 * ((x7 j).val : ℤ) - 5) ^ 2) = (175 : ℤ)) : False := by
  let f : Fin 23 → Fin 17 → ℤ := fun j => ![(2 * ((x0 j).val : ℤ) - 1) * (2 * ((x3 j).val : ℤ) - 1), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5), (2 * ((x0 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5), (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x2 j).val : ℤ) - 1), (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5), (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5), (2 * ((x1 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5), (2 * ((x2 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5), (2 * ((x2 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5), (2 * ((x2 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5), (2 * ((x3 j).val : ℤ) - 1) * (2 * ((x5 j).val : ℤ) - 5), (2 * ((x3 j).val : ℤ) - 1) * (2 * ((x6 j).val : ℤ) - 5), (2 * ((x3 j).val : ℤ) - 1) * (2 * ((x7 j).val : ℤ) - 5), (2 * ((x5 j).val : ℤ) - 5) ^ 2, (2 * ((x6 j).val : ℤ) - 5) ^ 2, (2 * ((x7 j).val : ℤ) - 5) ^ 2]
  have hm : ∀ i : Fin 17, (∑ j, f j i) = (![-1, -5, -5, -5, -1, -5, -5, -5, -5, -5, -5, -5, -5, -5, 175, 175, 175] : Fin 17 → ℤ) i := by
    intro i
    fin_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
    · simpa [f] using h4
    · simpa [f] using h5
    · simpa [f] using h6
    · simpa [f] using h7
    · simpa [f] using h8
    · simpa [f] using h9
    · simpa [f] using h10
    · simpa [f] using h11
    · simpa [f] using h12
    · simpa [f] using h13
    · simpa [f] using h14
    · simpa [f] using h15
    · simpa [f] using h16
  apply modular_moment_obstruction (![2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 17 → ℤ) (![-1, -5, -5, -5, -1, -5, -5, -5, -5, -5, -5, -5, -5, -5, 175, 175, 175] : Fin 17 → ℤ) f hm
  · intro j
    simpa [f] using profileR09_03_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
  · decide +kernel

end Hadamard
