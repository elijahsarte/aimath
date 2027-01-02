module

public import Hadamard.Algebra.Parity
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Divide each noninitial row difference by two using the sign-bit identity.
def differenceCore {n : ℕ} (A : ZMatrix (n+1)) : ZMatrix (n+1) :=
  fun i j => if i = 0 then A 0 j else bit (A 0 j) - bit (A i j)

-- This is an unrestricted determinant lattice, not just a normalized family.
theorem determinant_factor_two {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    A.det = (2 : ℤ)^n * (differenceCore A).det := by
  let s : Fin (n+1) → ℤ := fun i => if i = 0 then 1 else 2
  let c : Fin (n+1) → ℤ := fun i => if i = 0 then 0 else 1
  let B : ZMatrix (n+1) := Matrix.of (fun i j => s i * differenceCore A i j)
  have hdet : A.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    by_cases hi : i = 0
    · subst i
      simp [B, s, c, differenceCore]
    · change A i j = s i * differenceCore A i j + c i * (s 0 * differenceCore A 0 j)
      simp [s, c, differenceCore, hi]
      have h1 := sign_as_bit (hA i j)
      have h0 := sign_as_bit (hA 0 j)
      linarith only [h1, h0]
  have hs : (∏ i : Fin (n+1), s i) = (2 : ℤ)^n := by
    rw [Fin.prod_univ_succ]
    simp [s]
  calc
    A.det = B.det := hdet
    _ = (∏ i : Fin (n+1), s i) * (differenceCore A).det :=
      Matrix.det_mul_column s (differenceCore A)
    _ = _ := by rw [hs]

theorem determinant_divisible_two_pow {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    (2 : ℤ)^n ∣ A.det :=
  ⟨(differenceCore A).det, determinant_factor_two hA⟩

theorem score_factor_two {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    score A = 2^n * score (differenceCore A) := by
  have h := congrArg Int.natAbs (determinant_factor_two hA)
  simpa [score, Int.natAbs_mul, Int.natAbs_pow] using h

-- A binary core bordered by positive units, using the usual ±1 encoding.
def borderBinary {n : ℕ} (C : ZMatrix n) : ZMatrix (n+1) :=
  fun i j => Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * C i' j') j) i

theorem borderBinary_sign {n : ℕ} {C : ZMatrix n}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1) : IsSign (borderBinary C) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [borderBinary]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [borderBinary]
    · rcases hC i' j' with h | h <;> norm_num [borderBinary, h]

end Hadamard
