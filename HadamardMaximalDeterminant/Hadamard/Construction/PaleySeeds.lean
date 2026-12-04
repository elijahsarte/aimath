module

public import Hadamard.Construction.Optimal
@[expose] public section

namespace Hadamard

-- Concrete Paley witness of order 12, with every Gram entry kernel checked.
def paley12 : ZMatrix 12 := !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1; -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1; -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1; -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1; -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1; -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1; -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1; -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1; -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1; -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1; -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem paley12_orthogonal : orthogonalSigns (Fin 12) paley12 := by
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · have h : ∀ i j : Fin 12, gram paley12 i j =
        (Matrix.diagonal (fun _ : Fin 12 => (Fintype.card (Fin 12) : ℤ))) i j := by
      intro i
      fin_cases i <;> decide +kernel
    ext i j
    exact h i j

-- Concrete Paley witness of order 20, with every Gram entry kernel checked.
def paley20 : ZMatrix 20 := !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1; -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1; -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1; -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1; -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1; -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1; -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1; -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1; -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1; -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1; -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1; -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1; -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1; -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1; -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1; -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1; -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1; -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1; -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem paley20_orthogonal : orthogonalSigns (Fin 20) paley20 := by
  constructor
  · intro i
    fin_cases i <;> decide +kernel
  · have h : ∀ i j : Fin 20, gram paley20 i j =
        (Matrix.diagonal (fun _ : Fin 20 => (Fintype.card (Fin 20) : ℤ))) i j := by
      intro i
      fin_cases i <;> decide +kernel
    ext i j
    exact h i j

-- Doubling preserves existence at any seed order; this is not restricted
-- to the Sylvester seed.
theorem orthogonal_seed_doubling {n : ℕ} {A : ZMatrix n}
    (hA : orthogonalSigns (Fin n) A) (k : ℕ) :
    ∃ B : ZMatrix (n*2^k), orthogonalSigns (Fin (n*2^k)) B := by
  induction k with
  | zero =>
    simpa using (show ∃ B : ZMatrix n, orthogonalSigns (Fin n) B from ⟨A,hA⟩)
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    rw [pow_succ, ← Nat.mul_assoc]
    exact orthogonal_double hB

theorem paley12_family_maximum (k : ℕ) : ∃ d : ℕ,
    MaximumValue (12*2^k) d ∧ d*d = (12*2^k)^(12*2^k) := by
  obtain ⟨B,hB⟩ := orthogonal_seed_doubling paley12_orthogonal k
  exact ⟨score B, orthogonal_is_maximum (by positivity) hB, orthogonal_score_sq hB⟩

theorem paley20_family_maximum (k : ℕ) : ∃ d : ℕ,
    MaximumValue (20*2^k) d ∧ d*d = (20*2^k)^(20*2^k) := by
  obtain ⟨B,hB⟩ := orthogonal_seed_doubling paley20_orthogonal k
  exact ⟨score B, orthogonal_is_maximum (by positivity) hB, orthogonal_score_sq hB⟩

end Hadamard
