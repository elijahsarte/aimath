module

public import Hadamard.Algebra.Divisibility
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- The bordered sign encoding has the exact scaled determinant of its binary core.
theorem borderBinary_det {n : ℕ} {C : ZMatrix n}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) :
    (borderBinary C).det = (2 : ℤ)^n * (-C).det := by
  let B := differenceCore (borderBinary C)
  have h00 : B 0 0 = 1 := by simp [B, differenceCore, borderBinary]
  have hcol (i : Fin n) : B i.succ 0 = 0 := by
    simp [B, differenceCore, borderBinary]
  have hsub : B.submatrix Fin.succ Fin.succ = -C := by
    ext i j
    change differenceCore (borderBinary C) i.succ j.succ = -C i j
    rcases hC i j with h | h
    · simp [differenceCore, borderBinary, bit, h]
    · simp [differenceCore, borderBinary, bit, h]
  have hdet : B.det = (-C).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : (∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * B i.succ 0 *
        (B.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hcol i, mul_zero, zero_mul]
    rw [hz, add_zero, h00]
    simp [hsub]
  calc
    (borderBinary C).det = (2 : ℤ)^n * B.det := determinant_factor_two (borderBinary_sign hC)
    _ = _ := by rw [hdet]

theorem borderBinary_score {n : ℕ} {C : ZMatrix n}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) :
    score (borderBinary C) = 2^n * score C := by
  have h := congrArg Int.natAbs (borderBinary_det hC)
  rw [Matrix.det_neg] at h
  simpa [score, Int.natAbs_mul, Int.natAbs_pow] using h

-- A normalized upper certificate for arbitrary difference cores suffices for global optimality.
theorem order23_normalized_upper {A : ZMatrix 23} (hA : IsSign A)
    (h : score (differenceCore (n := 22) A) ≤ 662671875) :
    score A ≤ 2779447296000000 := by
  rw [score_factor_two hA]
  calc
    2^22 * score (differenceCore (n := 22) A) ≤ 2^22 * 662671875 :=
      Nat.mul_le_mul_left _ h
    _ = _ := by norm_num

end Hadamard
