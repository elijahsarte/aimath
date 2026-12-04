module

public import Hadamard.Construction.PaleySeeds
@[expose] public section

namespace Hadamard

theorem orthogonal_product_exists {m n : ℕ} {A : ZMatrix m} {B : ZMatrix n}
    (hA : orthogonalSigns (Fin m) A) (hB : orthogonalSigns (Fin n) B) :
    ∃ C : ZMatrix (m*n), orthogonalSigns (Fin (m*n)) C := by
  let e : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  exact ⟨(tensor A B).submatrix e e, orthogonal_reindex e (tensor_orthogonal hA hB)⟩

theorem paley240_family_maximum (k : ℕ) : ∃ d : ℕ,
    MaximumValue (240*2^k) d ∧ d*d = (240*2^k)^(240*2^k) := by
  obtain ⟨C,hC⟩ := orthogonal_product_exists paley12_orthogonal paley20_orthogonal
  have hC' : orthogonalSigns (Fin 240) C := hC
  obtain ⟨B,hB⟩ := orthogonal_seed_doubling hC' k
  exact ⟨score B, orthogonal_is_maximum (by positivity) hB, orthogonal_score_sq hB⟩

end Hadamard
