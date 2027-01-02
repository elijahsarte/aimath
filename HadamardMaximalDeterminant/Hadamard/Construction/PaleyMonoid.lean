module

public import Hadamard.Construction.PaleyProducts
public import Hadamard.Construction.PaleyPrimePower
@[expose] public section

namespace Hadamard

theorem orthogonal_power_exists {n : ℕ} {A : ZMatrix n}
    (hA : orthogonalSigns (Fin n) A) (k : ℕ) :
    ∃ B : ZMatrix (n^k), orthogonalSigns (Fin (n^k)) B := by
  induction k with
  | zero =>
    rw [pow_zero]
    simpa using sylvester_exists 0
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    rw [pow_succ]
    exact orthogonal_product_exists hB hA

theorem paley_monoid_maximum (a b c k : ℕ) : ∃ d : ℕ,
    MaximumValue (12^a*20^b*28^c*2^k) d ∧
    d*d = (12^a*20^b*28^c*2^k)^(12^a*20^b*28^c*2^k) := by
  obtain ⟨A,hA⟩ := orthogonal_power_exists paley12_orthogonal a
  obtain ⟨B,hB⟩ := orthogonal_power_exists paley20_orthogonal b
  obtain ⟨C,hC⟩ := orthogonal_power_exists paley28_orthogonal c
  obtain ⟨D,hD⟩ := orthogonal_product_exists hA hB
  obtain ⟨E,hE⟩ := orthogonal_product_exists hD hC
  obtain ⟨F,hF⟩ := orthogonal_seed_doubling hE k
  exact ⟨score F, orthogonal_is_maximum (by positivity) hF, orthogonal_score_sq hF⟩

end Hadamard
