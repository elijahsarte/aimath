module

public import Hadamard.Bounds.Spectral
public import Hadamard.Construction.Tensor
@[expose] public section

namespace Hadamard

-- Orthogonal sign witnesses attain the unrestricted bound, rather than just
-- producing a determinant of known size in a restricted constructive family.
theorem orthogonal_score_sq {n : ℕ} {A : ZMatrix n}
    (hA : orthogonalSigns (Fin n) A) : score A * score A = n^n := by
  have h := orthogonal_det_sq hA
  have ha : ((score A * score A : ℕ) : ℤ) = A.det * A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have he : ((score A * score A : ℕ) : ℤ) = (n : ℤ)^n := by
    rw [ha]
    simpa using h
  exact_mod_cast he

theorem orthogonal_is_maximum {n : ℕ} (hn : 0 < n) {A : ZMatrix n}
    (hA : orthogonalSigns (Fin n) A) : MaximumValue n (score A) := by
  refine ⟨⟨A, hA.1, rfl⟩, ?_⟩
  intro B hB
  have h := score_sq_bound hn hB
  rw [← orthogonal_score_sq hA] at h
  by_contra hnot
  have hlt : score A < score B := by omega
  have hp := Nat.mul_lt_mul_of_pos_right hlt (show 0 < score B by omega)
  have hq := Nat.mul_le_mul_left (score A) (Nat.le_of_lt hlt)
  exact (not_lt_of_ge h) (lt_of_le_of_lt hq hp)

-- Gives an exact maximum (expressed by its unique nonnegative square) for
-- every power-of-two order, including order one.
theorem sylvester_maximum (k : ℕ) : ∃ d : ℕ,
    MaximumValue (2^k) d ∧ d*d = (2^k)^(2^k) := by
  obtain ⟨A, hA⟩ := sylvester_exists k
  exact ⟨score A, orthogonal_is_maximum (pow_pos (by decide : 0 < (2 : ℕ)) _) hA,
    orthogonal_score_sq hA⟩

end Hadamard
