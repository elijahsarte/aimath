module

public import Hadamard.Certificates.Order23Data
@[expose] public section

namespace Hadamard
open scoped BigOperators
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness23_sign : IsSign witness23 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness23_factor : witness23.map (fun x : ℤ => (x : ℚ)) = lower23 * upper23 := by
  have h : ∀ i j : Fin 23, (witness23.map (fun x : ℤ => (x : ℚ))) i j = (lower23 * upper23) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower23_det : lower23.det = 1 := by
  have ht : lower23.IsLowerTriangular := by
    change ∀ i j : Fin 23, i < j → lower23 i j = 0
    intro i
    fin_cases i <;> decide +kernel
  rw [Matrix.det_of_isLowerTriangular lower23 ht]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper23_det : upper23.det = 2779447296000000 := by
  have ht : upper23.IsUpperTriangular := by
    change ∀ i j : Fin 23, j < i → upper23 i j = 0
    intro i
    fin_cases i <;> decide +kernel
  rw [Matrix.det_of_isUpperTriangular ht]
  decide +kernel

theorem witness23_det : witness23.det = 2779447296000000 := by
  have h : (witness23.det : ℚ) = 2779447296000000 := by
    rw [Int.cast_det, witness23_factor, Matrix.det_mul, lower23_det, upper23_det, one_mul]
  exact_mod_cast h

theorem witness23_score : score witness23 = 2779447296000000 := by
  rw [score, witness23_det]
  decide +kernel

theorem order23_lower {d : ℕ} (h : MaximumValue 23 d) : 2779447296000000 ≤ d := by
  simpa only [witness23_score] using h.2 witness23 witness23_sign

theorem order23_solution_of_upper
    (h : ∀ A : ZMatrix 23, IsSign A → score A ≤ 2779447296000000) : Order23Target :=
  ⟨⟨witness23, witness23_sign, witness23_score⟩, h⟩
end Hadamard
