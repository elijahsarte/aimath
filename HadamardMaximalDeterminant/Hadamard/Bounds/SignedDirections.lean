module

public import Hadamard.Bounds.RecordAttenuation
public import Hadamard.Algebra.Normalization
@[expose] public section

namespace Hadamard
open scoped BigOperators

def signedGramTotal23 (A : ZMatrix 23) (s : Fin 23 → ℤ) : ℤ :=
  ∑ i, ∑ j, s i * s j * gram A i j

theorem signedGram_entry23 (A : ZMatrix 23) (s : Fin 23 → ℤ) (i j : Fin 23) :
    gram (Matrix.diagonal s * A) i j = s i * s j * gram A i j := by
  simp only [gram_apply, Matrix.diagonal_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem signedGram_total23 (A : ZMatrix 23) (s : Fin 23 → ℤ) :
    totalGram23 (Matrix.diagonal s * A) = signedGramTotal23 A s := by
  unfold totalGram23 signedGramTotal23
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact signedGram_entry23 A s i j

theorem signedRows23_score (A : ZMatrix 23) (s : Fin 23 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : score (Matrix.diagonal s * A) = score A := by
  simp only [score, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul,
    sign_product_natAbs s hs, one_mul]

-- No restriction on s other than being a sign vector. All cuts of the Gram
-- matrix must pass the same record-level bounds, even without parity normalization.
theorem above_record_signed_direction23 {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) (s : Fin 23 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    87 ≤ signedGramTotal23 A s ∧ signedGramTotal23 A s ≤ 1583 ∧
      signedGramTotal23 A s % 8 = 7 := by
  let B : ZMatrix 23 := Matrix.diagonal s * A
  have hB : IsSign B := by
    intro i j
    change (Matrix.diagonal s * A) i j = 1 ∨ (Matrix.diagonal s * A) i j = -1
    rw [Matrix.diagonal_mul]
    exact sign_mul_sign (hs i) (hA i j)
  have hscore : score B = score A := signedRows23_score A s hs
  have hbig : 2^22*662671875 < score B := by simpa only [hscore] using hlarge
  have h := order23_above_record_total_interval hB hbig
  have hm := totalGram23_mod_eight hB
  change 87 ≤ totalGram23 (Matrix.diagonal s * A) ∧ totalGram23 (Matrix.diagonal s * A) ≤ 1583 at h
  change totalGram23 (Matrix.diagonal s * A) % 8 = 7 at hm
  rw [signedGram_total23] at h hm
  exact ⟨h.1,h.2,hm⟩

end Hadamard
