module

public import Hadamard.Algebra.Normalization
@[expose] public section

namespace Hadamard

-- Exact two-way attainment, not only equivalence of universal inequalities.
def BinaryMaximumValue (n d : ℕ) : Prop :=
  (∃ C : ZMatrix n, (∀ i j, C i j = 0 ∨ C i j = 1) ∧ score C = d) ∧
  ∀ C : ZMatrix n, (∀ i j, C i j = 0 ∨ C i j = 1) → score C ≤ d

theorem binary_max_to_sign {n d : ℕ} (h : BinaryMaximumValue n d) :
    MaximumValue (n+1) (2^n*d) := by
  obtain ⟨⟨C, hC, hs⟩, hu⟩ := h
  refine ⟨⟨borderBinary C, borderBinary_sign hC, ?_⟩, (binary_upper_iff n d).mp hu⟩
  rw [borderBinary_score hC, hs]

theorem sign_max_to_binary {n d : ℕ} (h : MaximumValue (n+1) d) :
    ∃ e, BinaryMaximumValue n e ∧ d = 2^n*e := by
  obtain ⟨⟨A, hA, hs⟩, hu⟩ := h
  let e := score (binaryCore A)
  have he : d = 2^n*e := hs.symm.trans (binaryCore_score hA)
  refine ⟨e, ⟨⟨binaryCore A, binaryCore_entries A, rfl⟩, ?_⟩, he⟩
  rw [he] at hu
  exact (binary_upper_iff n e).mpr hu

end Hadamard
