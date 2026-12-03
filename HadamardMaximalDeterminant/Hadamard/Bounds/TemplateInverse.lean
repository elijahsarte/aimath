module

public import Hadamard.Bounds.TemplateMoments
public import Hadamard.Algebra.Parity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- An independently supplied scaled inverse K of a Gram matrix forces a
-- diagonal identity on every column of every nonsingular realization.
-- This is generic, so certificates are not restricted to pure block templates.
theorem scaled_inverse_column_identity {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℚ)
    (t : ℚ) (hA : A.det ≠ 0)
    (hK : (A * A.transpose) * K = t • (1 : Matrix (Fin n) (Fin n) ℚ)) :
    A.transpose * K * A = t • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hleft : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => A⁻¹ * M * A) hK
  calc
    A.transpose * K * A = A⁻¹ * ((A * A.transpose) * K) * A := by
      symm
      calc
        _ = ((A⁻¹ * A) * A.transpose) * K * A := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hleft, one_mul]
    _ = A⁻¹ * (t • (1 : Matrix (Fin n) (Fin n) ℚ)) * A := h
    _ = t • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hleft]

-- The diagonal identity is the required quadratic form for each individual
-- column, with no positivity assumption on the candidate inverse certificate.
theorem scaled_inverse_column_quadratic {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℚ)
    (t : ℚ) (hA : A.det ≠ 0)
    (hK : (A * A.transpose) * K = t • (1 : Matrix (Fin n) (Fin n) ℚ)) (j : Fin n) :
    (∑ k, (∑ i, A i j * K i k) * A k j) = t := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M j j)
    (scaled_inverse_column_identity A K t hA hK)
  simpa [Matrix.mul_apply] using h

-- Every sign block sum belongs to the finite profile domain used by the
-- scalar modular certificates. No enumeration of sign matrices is assumed.
theorem sign_block_profile {k : ℕ} (u : Fin k → ℤ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∃ x : Fin (k+1), (∑ i, u i) = 2*(x.val : ℤ)-k := by
  have hb0 (i : Fin k) : 0 ≤ bit (u i) := by
    unfold bit
    split <;> norm_num
  have hb1 (i : Fin k) : bit (u i) ≤ 1 := by
    unfold bit
    split <;> norm_num
  have h0 : 0 ≤ negCount u := Finset.sum_nonneg (fun i _ => hb0 i)
  have h1 : negCount u ≤ (k : ℤ) := by
    calc
      _ ≤ ∑ _i : Fin k, (1 : ℤ) := Finset.sum_le_sum (fun i _ => hb1 i)
      _ = _ := by simp
  have hs : (∑ i, u i) = (k : ℤ)-2*negCount u := by
    calc
      _ = ∑ i : Fin k, (1 - 2*bit (u i)) := Finset.sum_congr rfl (fun i _ => sign_as_bit (hu i))
      _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, negCount]
  let a : ℤ := (k : ℤ)-negCount u
  have ha0 : 0 ≤ a := by dsimp [a]; omega
  have hac : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  have ha : a.toNat < k+1 := by dsimp [a] at hac; omega
  refine ⟨⟨a.toNat, ha⟩, ?_⟩
  change (∑ i, u i) = 2*(a.toNat : ℤ)-k
  rw [hs, hac]
  dsimp [a]
  ring

end Hadamard
