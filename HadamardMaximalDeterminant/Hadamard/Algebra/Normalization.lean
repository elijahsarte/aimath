module

public import Hadamard.Algebra.BinaryReduction
@[expose] public section

namespace Hadamard
open scoped BigOperators

theorem sign_mul_sign {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with h | h <;> rcases hy with k | k <;> norm_num [h,k]

theorem sign_product_natAbs {ι : Type*} [Fintype ι] (s : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : (∏ i, s i).natAbs = 1 := by
  have hp : (∏ i, s i) * (∏ i, s i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => sign_sq (hs i))
  have h := congrArg Int.natAbs hp
  rw [Int.natAbs_mul] at h
  change (∏ i, s i).natAbs * (∏ i, s i).natAbs = 1 at h
  have hn : (∏ i, s i).natAbs ≤ 1 := by
    by_contra hh
    have h2 : 2 ≤ (∏ i, s i).natAbs := by omega
    have hm := Nat.mul_le_mul h2 h2
    omega
  have hz : (∏ i, s i).natAbs ≠ 0 := by
    intro hz
    rw [hz] at h
    omega
  omega

theorem sign_scale_score {n : ℕ} (A : ZMatrix n) (s t : Fin n → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1) :
    score (Matrix.diagonal s * A * Matrix.diagonal t) = score A := by
  simp only [score, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul,
    sign_product_natAbs s hs, sign_product_natAbs t ht, one_mul, mul_one]

-- The first row and column can be made positive simultaneously.
def normalizeSign {n : ℕ} (A : ZMatrix (n+1)) : ZMatrix (n+1) :=
  Matrix.diagonal (fun i => A i 0 * A 0 0) * A * Matrix.diagonal (fun j => A 0 j)

theorem normalizeSign_apply {n : ℕ} (A : ZMatrix (n+1)) (i j : Fin (n+1)) :
    normalizeSign A i j = (A i 0 * A 0 0) * A i j * A 0 j := by
  simp only [normalizeSign, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem normalizeSign_sign {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    IsSign (normalizeSign A) := by
  intro i j
  rw [normalizeSign_apply]
  exact sign_mul_sign (sign_mul_sign (sign_mul_sign (hA i 0) (hA 0 0)) (hA i j)) (hA 0 j)

theorem normalizeSign_row {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) (j : Fin (n+1)) :
    normalizeSign A 0 j = 1 := by
  rw [normalizeSign_apply, sign_sq (hA 0 0), one_mul, sign_sq (hA 0 j)]

theorem normalizeSign_col {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) (i : Fin (n+1)) :
    normalizeSign A i 0 = 1 := by
  rw [normalizeSign_apply]
  calc
    A i 0 * A 0 0 * A i 0 * A 0 0 = (A i 0 * A i 0) * (A 0 0 * A 0 0) := by ring
    _ = 1 := by rw [sign_sq (hA i 0), sign_sq (hA 0 0), one_mul]

theorem normalizeSign_score {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    score (normalizeSign A) = score A :=
  sign_scale_score A _ _ (fun i => sign_mul_sign (hA i 0) (hA 0 0)) (hA 0)

def binaryCore {n : ℕ} (A : ZMatrix (n+1)) : ZMatrix n :=
  fun i j => bit (normalizeSign A i.succ j.succ)

theorem binaryCore_entries {n : ℕ} (A : ZMatrix (n+1)) :
    ∀ i j, binaryCore A i j = 0 ∨ binaryCore A i j = 1 := by
  intro i j
  unfold binaryCore bit
  by_cases h : normalizeSign A i.succ j.succ = -1 <;> simp [h]

theorem border_binaryCore {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    borderBinary (binaryCore A) = normalizeSign A := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [normalizeSign_row hA]
    simp [borderBinary]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · rw [normalizeSign_col hA]
      simp [borderBinary]
    · change 1 - 2 * bit (normalizeSign A i'.succ j'.succ) = normalizeSign A i'.succ j'.succ
      exact (sign_as_bit (normalizeSign_sign hA i'.succ j'.succ)).symm

theorem binaryCore_score {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    score A = 2^n * score (binaryCore A) := by
  calc
    score A = score (normalizeSign A) := (normalizeSign_score hA).symm
    _ = score (borderBinary (binaryCore A)) := congrArg score (border_binaryCore hA).symm
    _ = _ := borderBinary_score (binaryCore_entries A)

-- Exact universal equivalence of the two upper-bound problems, not a relaxation.
theorem binary_upper_iff (n d : ℕ) :
    (∀ C : ZMatrix n, (∀ i j, C i j = 0 ∨ C i j = 1) → score C ≤ d) ↔
    (∀ A : ZMatrix (n+1), IsSign A → score A ≤ 2^n*d) := by
  constructor
  · intro h A hA
    rw [binaryCore_score hA]
    exact Nat.mul_le_mul_left _ (h (binaryCore A) (binaryCore_entries A))
  · intro h C hC
    have hc := h (borderBinary C) (borderBinary_sign hC)
    rw [borderBinary_score hC] at hc
    exact Nat.le_of_mul_le_mul_left hc (pow_pos (by decide : 0 < (2 : ℕ)) _)

end Hadamard
