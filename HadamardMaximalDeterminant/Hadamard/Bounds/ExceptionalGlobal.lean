module

public import Hadamard.Bounds.ProjectionBudget
public import Hadamard.Algebra.Normalization
public import Hadamard.Bounds.GramCuts
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Any selected ordered pair can occupy the first two rows, with the same
-- permutation applied to the columns to preserve the determinant exactly.
theorem order23_move_pair (i j : Fin 23) (hij : i ≠ j) :
    ∃ e : Fin 23 ≃ Fin 23, e 0 = i ∧ e 1 = j := by
  let e0 := Equiv.swap (0 : Fin 23) i
  let k := e0.symm j
  have he0 : e0 0 = i := Equiv.swap_apply_left _ _
  have hk : k ≠ 0 := by
    intro h
    have h' := congrArg e0 h
    rw [he0] at h'
    change e0 (e0.symm j) = i at h'
    rw [Equiv.apply_symm_apply] at h'
    exact hij h'.symm
  let e := (Equiv.swap (1 : Fin 23) k).trans e0
  refine ⟨e, ?_, ?_⟩
  · change e0 (Equiv.swap (1 : Fin 23) k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 23) ≠ 1) hk.symm, he0]
  · change e0 (Equiv.swap (1 : Fin 23) k 1) = j
    rw [Equiv.swap_apply_left]
    exact e0.apply_symm_apply j

theorem order23_any_exceptional_upper {A : ZMatrix 23} (hA : IsSign A)
    (i j : Fin 23) (hij : i ≠ j) (hc : 9 ≤ rowDot (A j) (A i)^2) :
    score A ≤ 2^22 * 1058960404 := by
  obtain ⟨e, he0, he1⟩ := order23_move_pair i j hij
  let B : ZMatrix 23 := A.submatrix e e
  have hB : IsSign B := fun u v => hA (e u) (e v)
  have hdot : rowDot (B 1) (B 0) = rowDot (A j) (A i) := by
    change (∑ k : Fin 23, A (e 1) (e k) * A (e 0) (e k)) = _
    rw [he1, he0]
    exact Equiv.sum_comp e (fun k => A j k * A i k)
  have hcoef : projectionCoeff B (0 : Fin 22).succ = rowDot (A j) (A i) := by
    change projectionCoeff B (1 : Fin 23) = _
    simpa [projectionCoeff] using hdot
  have hb := order23_exceptional_upper hB (by rw [hcoef]; exact hc)
  have hd : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  simpa only [score, hd] using hb

-- Parity-normalize every row; all the squared correlations are preserved.
def parityMatrix23 (A : ZMatrix 23) : ZMatrix 23 :=
  Matrix.of fun i j => evenRow (A i) j

theorem parityMatrix23_sign {A : ZMatrix 23} (hA : IsSign A) : IsSign (parityMatrix23 A) :=
  fun i j => evenRow_sign (hA i) j

theorem parityMatrix23_det_sq (A : ZMatrix 23) :
    (parityMatrix23 A).det * (parityMatrix23 A).det = A.det * A.det := by
  let s : Fin 23 → ℤ := fun i => if negCount (A i) % 2 = 0 then 1 else -1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := by
    intro i
    unfold s
    split <;> simp
  have h : parityMatrix23 A = Matrix.diagonal s * A := by
    ext i j
    by_cases hi : negCount (A i) % 2 = 0
    · simp only [parityMatrix23, Matrix.of_apply, evenRow, s, Matrix.diagonal_mul, hi, ite_true, one_mul]
    · simp only [parityMatrix23, Matrix.of_apply, evenRow, s, Matrix.diagonal_mul, hi, ite_false, neg_one_mul]
  rw [h]
  exact row_sign_det_sq A s hs

theorem parityMatrix23_gram_sq (A : ZMatrix 23) (i j : Fin 23) :
    (gram (parityMatrix23 A) i j)^2 = (gram A i j)^2 := by
  by_cases hi : negCount (A i) % 2 = 0
  · by_cases hj : negCount (A j) % 2 = 0
    · simp only [gram_apply, parityMatrix23, Matrix.of_apply, evenRow, hi, hj, ite_true]
    · simp only [gram_apply, parityMatrix23, Matrix.of_apply, evenRow, hi, ite_true, hj, ite_false,
        mul_neg, Finset.sum_neg_distrib, neg_sq]
  · by_cases hj : negCount (A j) % 2 = 0
    · simp only [gram_apply, parityMatrix23, Matrix.of_apply, evenRow, hi, ite_false, hj, ite_true,
        neg_mul, Finset.sum_neg_distrib, neg_sq]
    · simp only [gram_apply, parityMatrix23, Matrix.of_apply, evenRow, hi, hj, ite_false, neg_mul_neg]

-- If no exceptional pair exists, parity forces every off-diagonal entry to -1.
def uniformGram23 : ZMatrix 23 := Matrix.of fun i j => if i = j then 23 else -1

theorem parityMatrix23_uniform {A : ZMatrix 23} (hA : IsSign A)
    (h : ∀ i j : Fin 23, i ≠ j → (gram A i j)^2 < 9) :
    gram (parityMatrix23 A) = uniformGram23 := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [gram_diag (parityMatrix23_sign hA)]
    simp [uniformGram23]
  · have hm := odd_normalized_dot_mod_four (hA i) (hA j) (by decide)
    change (gram (parityMatrix23 A) i j) % 4 = (Fintype.card (Fin 23) : ℤ) % 4 at hm
    norm_num at hm
    have hs : (gram (parityMatrix23 A) i j)^2 < 9 := by
      rw [parityMatrix23_gram_sq]
      exact h i j hij
    let z := gram (parityMatrix23 A) i j
    change z^2 < 9 at hs
    change z % 4 = 3 at hm
    have hlo : -3 < z := by
      by_contra hh
      have hp := mul_nonneg (show 0 ≤ -z-3 by omega) (show 0 ≤ -z+3 by omega)
      nlinarith only [hp, hs]
    have hhi : z < 3 := by
      by_contra hh
      have hp := mul_nonneg (show 0 ≤ z-3 by omega) (show 0 ≤ z+3 by omega)
      nlinarith only [hp, hs]
    have hz : z = -1 := by omega
    simpa [uniformGram23, hij, z] using hz

-- A rank-one determinant identity avoids expanding a 23! Leibniz sum.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem uniformGram23_det : uniformGram23.det = (24 : ℤ)^22 := by
  let U : Matrix (Fin 23) (Fin 1) ℤ := Matrix.of fun _ _ => 1
  let V : Matrix (Fin 1) (Fin 23) ℤ := Matrix.of fun _ _ => 1
  let K : ZMatrix 23 := 1 + U * V
  have hk : K.det = 24 := by
    change (1 + U * V).det = _
    rw [Matrix.det_one_add_mul_comm, Matrix.det_unique]
    decide +kernel
  have hp : uniformGram23 * K = (24 : ℤ) • (1 : ZMatrix 23) := by
    have hh : ∀ i j : Fin 23, (uniformGram23 * K) i j = ((24 : ℤ) • (1 : ZMatrix 23)) i j := by
      intro i
      fin_cases i <;> decide +kernel
    ext i j
    exact hh i j
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_mul, hk, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  change uniformGram23.det * 24 = (24 : ℤ)^23 at hd
  norm_num at hd ⊢
  omega

theorem order23_no_exceptional_upper {A : ZMatrix 23} (hA : IsSign A)
    (h : ∀ i j : Fin 23, i ≠ j → (gram A i j)^2 < 9) : score A ≤ 2^22 * 1058960404 := by
  have hg := congrArg Matrix.det (parityMatrix23_uniform hA h)
  rw [gram_det, parityMatrix23_det_sq, uniformGram23_det] at hg
  have habs : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← habs] at hg
  have hs : score A * score A = (24 : ℕ)^22 := by exact_mod_cast hg
  by_contra hn
  have hb : 2^22 * 1058960404 + 1 ≤ score A := by omega
  have hm := Nat.mul_le_mul hb hb
  rw [hs] at hm
  have hbad : (24 : ℕ)^22 < (2^22 * 1058960404 + 1)*(2^22 * 1058960404 + 1) := by decide +kernel
  exact (not_lt_of_ge hm) hbad

-- Exhaustive dichotomy; no exceptional-correlation hypothesis remains.
theorem order23_exceptional_global_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22 * 1058960404 := by
  by_cases h : ∃ i j : Fin 23, i ≠ j ∧ 9 ≤ (gram A j i)^2
  · obtain ⟨i,j,hij,hc⟩ := h
    exact order23_any_exceptional_upper hA i j hij hc
  · apply order23_no_exceptional_upper hA
    intro i j hij
    by_contra hn
    exact h ⟨j,i,hij.symm,by omega⟩

end Hadamard
