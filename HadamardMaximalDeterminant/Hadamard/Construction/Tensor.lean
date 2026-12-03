module

public import Hadamard.Core
@[expose] public section

namespace Hadamard
open scoped BigOperators

def tensor {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : Matrix (ι × κ) (ι × κ) ℤ :=
  fun i j => A i.1 j.1 * B i.2 j.2

theorem tensor_sign {ι κ : Type*} {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (ha : IsSign A) (hb : IsSign B) : IsSign (tensor A B) := by
  intro i j
  rcases ha i.1 j.1 with h | h <;> rcases hb i.2 j.2 with h' | h' <;>
    simp [tensor, h, h']

theorem gram_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (i j : ι × κ) :
    gram (tensor A B) i j = gram A i.1 j.1 * gram B i.2 j.2 := by
  simp only [gram_apply, tensor, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tensor_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (ha : orthogonalSigns ι A) (hb : orthogonalSigns κ B) :
    orthogonalSigns (ι × κ) (tensor A B) := by
  refine ⟨tensor_sign ha.1 hb.1, ?_⟩
  ext i j
  rw [gram_tensor, ha.2, hb.2]
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2
  · have he : i = j := Prod.ext h1 h2
    simp [Fintype.card_prod, *]
  · have he : i ≠ j := fun h => h2 (congrArg Prod.snd h)
    simp [*]
  · have he : i ≠ j := fun h => h1 (congrArg Prod.fst h)
    simp [*]
  · have he : i ≠ j := fun h => h1 (congrArg Prod.fst h)
    simp [*]

-- A verified seed for repeated tensor construction.
def seedTwo : ZMatrix 2 := ![![1, 1], ![1, -1]]

theorem seedTwo_orthogonal : orthogonalSigns (Fin 2) seedTwo := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel

-- Reindex an orthogonal sign matrix without changing its order or Gram relation.
theorem orthogonal_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) {A : Matrix ι ι ℤ}
    (hA : orthogonalSigns ι A) :
    orthogonalSigns κ (A.submatrix e e) := by
  constructor
  · intro i j
    exact hA.1 (e i) (e j)
  · ext i j
    calc
      gram (A.submatrix e e) i j = gram A (e i) (e j) := by
        simp only [gram_apply, Matrix.submatrix_apply]
        exact e.sum_comp (fun k => A (e i) k * A (e j) k)
      _ = Matrix.diagonal (fun _ : κ => (Fintype.card κ : ℤ)) i j := by
        rw [hA.2, Fintype.card_congr e]
        by_cases h : i = j
        · subst j
          simp
        · have he : e i ≠ e j := fun h' => h (e.injective h')
          simp [h, he]

-- Sylvester construction, closed under doubling on the canonical Fin indices.
theorem orthogonal_double {n : ℕ} {A : ZMatrix n}
    (hA : orthogonalSigns (Fin n) A) :
    ∃ B : ZMatrix (n*2), orthogonalSigns (Fin (n*2)) B := by
  let e : Fin (n*2) ≃ Fin n × Fin 2 := finProdFinEquiv.symm
  exact ⟨(tensor A seedTwo).submatrix e e,
    orthogonal_reindex e (tensor_orthogonal hA seedTwo_orthogonal)⟩

theorem sylvester_exists (k : ℕ) :
    ∃ A : ZMatrix (2^k), orthogonalSigns (Fin (2^k)) A := by
  induction k with
  | zero =>
    refine ⟨(fun _ _ => 1), ?_⟩
    change orthogonalSigns (Fin 1) (fun _ _ => 1)
    constructor
    · intro i j
      exact Or.inl rfl
    · ext i j
      fin_cases i; fin_cases j; decide +kernel
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    rw [pow_succ]
    exact orthogonal_double hA

end Hadamard
