module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Hadamard
open scoped BigOperators

abbrev ZMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def IsSign {ι κ : Type*} (A : Matrix ι κ ℤ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

def gram {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) : Matrix ι ι ℤ :=
  A * A.transpose

def orthogonalSigns (ι : Type*) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : Prop :=
  IsSign A ∧ gram A = Matrix.diagonal (fun _ => (Fintype.card ι : ℤ))

def score {n : ℕ} (A : ZMatrix n) : ℕ := A.det.natAbs

def MaximumValue (n d : ℕ) : Prop :=
  (∃ A : ZMatrix n, IsSign A ∧ score A = d) ∧
  ∀ A : ZMatrix n, IsSign A → score A ≤ d

def MaximumFunctionExists : Prop := ∃ f : ℕ → ℕ, ∀ n, MaximumValue n (f n)

def HadamardConjecture : Prop := ∀ k : ℕ, 0 < k →
  ∃ A : ZMatrix (4*k), orthogonalSigns (Fin (4*k)) A

def Order23Target : Prop := MaximumValue 23 2779447296000000

theorem sign_sq {x : ℤ} (h : x = 1 ∨ x = -1) : x*x = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem gram_apply {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (i j : ι) :
    gram A i j = ∑ k : κ, A i k * A j k := by
  rfl

theorem gram_diag {ι κ : Type*} [Fintype κ] {A : Matrix ι κ ℤ}
    (h : IsSign A) (i : ι) : gram A i i = (Fintype.card κ : ℤ) := by
  rw [gram_apply]
  calc
    (∑ k : κ, A i k * A i k) = ∑ _k : κ, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact sign_sq (h i k)
    _ = (Fintype.card κ : ℤ) := by simp

theorem gram_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    (gram A).det = A.det * A.det := by
  simp only [gram, Matrix.det_mul, Matrix.det_transpose]

theorem orthogonal_det_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (h : orthogonalSigns ι A) :
    A.det * A.det = (Fintype.card ι : ℤ) ^ Fintype.card ι := by
  rw [← gram_det, h.2, Matrix.det_diagonal]
  simp

end Hadamard
