module

public import Hadamard.Bounds.GradedExceptional
@[expose] public section

namespace Hadamard
open scoped BigOperators

def generalParityMatrix {n : ℕ} (A : ZMatrix n) : ZMatrix n :=
  Matrix.of fun i j => evenRow (A i) j

theorem generalParityMatrix_sign {n : ℕ} {A : ZMatrix n} (hA : IsSign A) : IsSign (generalParityMatrix A) :=
  fun i j => evenRow_sign (hA i) j

theorem generalParityMatrix_det_sq {n : ℕ} (A : ZMatrix n) :
    (generalParityMatrix A).det * (generalParityMatrix A).det = A.det * A.det := by
  let s : Fin n → ℤ := fun i => if negCount (A i) % 2 = 0 then 1 else -1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := by
    intro i
    unfold s
    split <;> simp
  have h : generalParityMatrix A = Matrix.diagonal s * A := by
    ext i j
    by_cases hi : negCount (A i) % 2 = 0
    · simp only [generalParityMatrix, Matrix.of_apply, evenRow, s, Matrix.diagonal_mul, hi, ite_true, one_mul]
    · simp only [generalParityMatrix, Matrix.of_apply, evenRow, s, Matrix.diagonal_mul, hi, ite_false, neg_one_mul]
  rw [h]
  exact row_sign_det_sq A s hs

theorem generalParityMatrix_mod_four {n : ℕ} {A : ZMatrix n}
    (hA : IsSign A) (hn : n%2=1) (h4 : (n : ℤ)%4=3) (i j : Fin n) :
    (gram (generalParityMatrix A) i j)%4=3 := by
  have hm := odd_normalized_dot_mod_four (hA i) (hA j) (by simpa using hn)
  change (gram (generalParityMatrix A) i j)%4 = (Fintype.card (Fin n) : ℤ)%4 at hm
  simpa [h4] using hm

-- Exact lattice energy, valid for every order with the indicated parity.
def parityIndex (x : ℤ) : ℤ := (x+1)/4

theorem parity_index_identity (x : ℤ) (h : x%4=3) :
    x^2 = 2*x+3+16*parityIndex x*(parityIndex x-1) := by
  have hx : x = 4*parityIndex x-1 := by unfold parityIndex; omega
  calc
    x^2 = (4*parityIndex x-1)^2 := by rw [← hx]
    _ = 2*x+3+16*parityIndex x*(parityIndex x-1) := by
      have hlin : 2*x = 8*parityIndex x-2 := by omega
      rw [hlin]
      ring

theorem parity_index_nonneg (x : ℤ) : 0 ≤ parityIndex x*(parityIndex x-1) := by
  by_cases h : parityIndex x ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

-- This is a general-order exact identity, not an asymptotic approximation.
theorem gram_parity_energy_exact {n : ℕ} (A : ZMatrix n)
    (hm : ∀ i j, (gram A i j)%4=3) :
    (∑ i, ∑ j, (gram A i j)^2) =
      2*(∑ i, ∑ j, gram A i j)+3*(n : ℤ)^2+
      16*(∑ i, ∑ j, parityIndex (gram A i j)*(parityIndex (gram A i j)-1)) := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (2*gram A i j+3+16*(parityIndex (gram A i j)*(parityIndex (gram A i j)-1))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simpa only [mul_assoc] using parity_index_identity (gram A i j) (hm i j)
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, pow_two] <;> ring

-- The order-23 search now has an exact, rather than two-tier, lattice budget.
theorem order23_exact_lattice_budget {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4=3) (hlarge : 2^22*662671875 < score A) :
    (∑ i, ∑ j, parityIndex (gram A i j)*(parityIndex (gram A i j)-1)) ≤ 809 := by
  have hf := order23_above_record_eighth_frobenius_cap hA hlarge
  have hs := (order23_above_record_total_interval hA hlarge).1
  have he := gram_parity_energy_exact A hm
  unfold totalGram23 at hs
  norm_num at he
  omega

end Hadamard
