module

public import Hadamard.Bounds.NonTemplate
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Integer row scaling 2:3; jointly controls column energy and pair correlation.
def coupledTwoThree23Scale (i : Fin 23) : ℤ := if i = 1 then 3 else 2

def coupledTwoThree23 (A : ZMatrix 23) : ZMatrix 23 :=
  Matrix.of fun i j => coupledTwoThree23Scale i * projected A i j

theorem coupledTwoThree23_det (A : ZMatrix 23) :
    (coupledTwoThree23 A).det = ((23 : ℤ)^23*3*2^22)*A.det := by
  have hs : (∏ i : Fin 23, coupledTwoThree23Scale i) = (3 : ℤ)*2^22 := by decide +kernel
  change (Matrix.of fun i j => coupledTwoThree23Scale i * projected A i j).det = _
  rw [Matrix.det_mul_column, hs, projected_det]
  change ((3 : ℤ)*2^22)*((23 : ℤ)^23*A.det) = _
  ring

theorem coupledTwoThree23_diag {A : ZMatrix 23} (hA : IsSign A) (i : Fin 23) :
    gram (coupledTwoThree23 A) i i = (coupledTwoThree23Scale i)^2 *
      (12167 - 23*(projectionCoeff A i)^2) := by
  have he : gram (coupledTwoThree23 A) i i = (coupledTwoThree23Scale i)^2 * gram (projected A) i i := by
    rw [gram_apply, gram_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (coupledTwoThree23Scale i * projected A i j) *
      (coupledTwoThree23Scale i * projected A i j) = _
    ring
  rw [he, projected_diag hA]
  norm_num

-- Exact integer trace reduction for the weighted projection; the threshold
-- is deliberately independent of the parity and spectral arguments.
theorem coupledTwoThree23_budget {A : ZMatrix 23}
    (t : ℕ) (ht : (∑ i, gram (coupledTwoThree23 A) i i) ≤ (t : ℤ)) :
    (23 : ℕ)^23*(23^23*3*2^22)^2*(score A*score A) ≤ t^23 := by
  have hb := integer_trace_bound (by decide : 0 < 23) (coupledTwoThree23 A)
  have htrR : ((∑ i, gram (coupledTwoThree23 A) i i : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ ((∑ i, gram (coupledTwoThree23 A) i i : ℤ) : ℝ) / 23 := by
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (show (0 : ℤ) ≤ ∑ i, gram (coupledTwoThree23 A) i i by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hm : ((∑ i, gram (coupledTwoThree23 A) i i : ℤ) : ℝ) / 23 ≤ (t : ℝ)/23 :=
    div_le_div_of_nonneg_right htrR (by norm_num)
  have h := le_trans hb (pow_le_pow_left₀ h0 hm 23)
  rw [coupledTwoThree23_det, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 23^23)] at h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have hi : (23 : ℤ)^23*(23^23*3*2^22)^2*(A.det*A.det) ≤ (t : ℤ)^23 := by
    exact_mod_cast (show (23 : ℝ)^23*(23^23*3*2^22)^2*((A.det : ℝ)*(A.det : ℝ)) ≤ (t : ℝ)^23 by
      calc
        _ = (((23 : ℝ)^23*3*2^22)*(A.det : ℝ))*(((23 : ℝ)^23*3*2^22)*(A.det : ℝ))*23^23 := by ring
        _ ≤ _ := h)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at hi
  exact_mod_cast hi

-- Exact trace, retaining all correlation energy rather than discarding it.
theorem coupledTwoThree23_trace_exact {A : ZMatrix 23} (hA : IsSign A) :
    (∑ i, gram (coupledTwoThree23 A) i i) =
      1180199 - 92*(∑ i : Fin 23, (projectionCoeff A i)^2) - 115*(projectionCoeff A (1 : Fin 23))^2 := by
  have hp (i : Fin 23) : gram (coupledTwoThree23 A) i i =
      4*(12167-23*(projectionCoeff A i)^2) +
        (if i=1 then 5*(12167-23*(projectionCoeff A (1 : Fin 23))^2) else 0) := by
    rw [coupledTwoThree23_diag hA]
    by_cases h : i=1
    · subst i
      norm_num [coupledTwoThree23Scale]
      ring
    · norm_num [coupledTwoThree23Scale,h]
  calc
    _ = ∑ i : Fin 23, (4*(12167-23*(projectionCoeff A i)^2) +
        (if i=1 then 5*(12167-23*(projectionCoeff A (1 : Fin 23))^2) else 0)) :=
      Finset.sum_congr rfl (fun i _ => hp i)
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring

-- For an above-record determinant the integer trace cannot be too small.
theorem coupledTwoThree23_record_first {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) :
    92*(∑ i : Fin 23, (projectionCoeff A i)^2) + 115*(projectionCoeff A (1 : Fin 23))^2 ≤ 69724 := by
  have ht := coupledTwoThree23_trace_exact hA
  by_contra hn
  have htrace : (∑ i, gram (coupledTwoThree23 A) i i) ≤ (1110474 : ℤ) := by omega
  have hb := coupledTwoThree23_budget (A := A) 1110474 htrace
  rw [score_factor_two hA] at hb hlarge
  have hk : 662671876 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hh := Nat.mul_le_mul_left (23^23*(23^23*3*2^22)^2) (Nat.mul_le_mul hm hm)
  have hbad : (1110474 : ℕ)^23 < 23^23*(23^23*3*2^22)^2*((2^22*662671876)*(2^22*662671876)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hh hb)) hbad

-- Reindex arbitrary distinct rows to zero and one.
theorem order23_above_record_TwoThree_energy {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) (i j : Fin 23) (hij : i ≠ j) :
    92*(columnEnergy23 A i-529) + 115*(gram A j i)^2 ≤ 69724 := by
  obtain ⟨e, he0, he1⟩ := order23_move_pair i j hij
  let B : ZMatrix 23 := A.submatrix e e
  have hB : IsSign B := fun u v => hA (e u) (e v)
  have hg : columnEnergy23 B 0 = columnEnergy23 A i := by
    unfold columnEnergy23
    rw [show gram B = (gram A).submatrix e e from gram_reindex23 A e]
    change (∑ k, (gram A (e k) (e 0))^2) = _
    rw [he0]
    exact Equiv.sum_comp e (fun k => (gram A k i)^2)
  have hsum : columnEnergy23 B 0 = 529+∑ k : Fin 22, (projectionCoeff B k.succ)^2 := by
    unfold columnEnergy23
    rw [Fin.sum_univ_succ, gram_diag hB]
    change (529 : ℤ) + (∑ k : Fin 22, (gram B k.succ 0)^2) = _
    congr 1
  have hsum' : (∑ k : Fin 23, (projectionCoeff B k)^2) = ∑ k : Fin 22, (projectionCoeff B k.succ)^2 := by
    rw [Fin.sum_univ_succ]
    simp [projectionCoeff]
  have hdot : rowDot (B 1) (B 0) = rowDot (A j) (A i) := by
    change (∑ k : Fin 23, A (e 1) (e k) * A (e 0) (e k)) = _
    rw [he1, he0]
    exact Equiv.sum_comp e (fun k => A j k * A i k)
  have hcoef : projectionCoeff B (1 : Fin 23) = gram A j i := by
    simpa [projectionCoeff, gram_apply, rowDot] using hdot
  have hd : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  have hlargeB : 2^22*662671875 < score B := by simpa only [score, hd] using hlarge
  have hb := coupledTwoThree23_record_first hB hlargeB
  rw [hcoef] at hb
  omega

theorem order23_above_record_TwoThree_column_cap {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) (i j : Fin 23) (hij : i ≠ j)
    (hc : 289 ≤ (gram A j i)^2) : columnEnergy23 A i ≤ 919 := by
  have hb := order23_above_record_TwoThree_energy hA hlarge i j hij
  have hm := columnEnergy23_mod_eight hA i
  omega

end Hadamard
