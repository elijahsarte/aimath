module

public import Hadamard.Bounds.NonTemplate
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Rescale the most strongly projected row separately. This avoids wasting
-- the trace budget on a very short residual row.
def weightedProjectionScale23 (i : Fin 23) : ℤ := if i = 1 then 23 else 13

def weightedProjection23 (A : ZMatrix 23) : ZMatrix 23 :=
  Matrix.of fun i j => weightedProjectionScale23 i * projected A i j

theorem weightedProjection23_det (A : ZMatrix 23) :
    (weightedProjection23 A).det = ((23 : ℤ)^24*13^22)*A.det := by
  have hs : (∏ i : Fin 23, weightedProjectionScale23 i) = (23 : ℤ)*13^22 := by decide +kernel
  change (Matrix.of fun i j => weightedProjectionScale23 i * projected A i j).det = _
  rw [Matrix.det_mul_column, hs, projected_det]
  change ((23 : ℤ)*13^22)*((23 : ℤ)^23*A.det) = _
  ring

theorem weightedProjection23_diag {A : ZMatrix 23} (hA : IsSign A) (i : Fin 23) :
    gram (weightedProjection23 A) i i = (weightedProjectionScale23 i)^2 *
      (12167 - 23*(projectionCoeff A i)^2) := by
  have he : gram (weightedProjection23 A) i i = (weightedProjectionScale23 i)^2 * gram (projected A) i i := by
    rw [gram_apply, gram_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (weightedProjectionScale23 i * projected A i j) *
      (weightedProjectionScale23 i * projected A i j) = _
    ring
  rw [he, projected_diag hA]
  norm_num

-- A single large correlation lowers one diagonal after projection.
theorem weightedProjection23_trace {A : ZMatrix 23} (hA : IsSign A) (b : ℤ)
    (hc : b ≤ (projectionCoeff A (1 : Fin 23))^2) :
    (∑ i, gram (weightedProjection23 A) i i) ≤ 13^2*22*12167+23^2*(12167-23*b) := by
  have hp (i : Fin 23) : gram (weightedProjection23 A) i i ≤
      (if i = 1 then 23^2*(12167-23*b) else 13^2*12167 : ℤ) := by
    rw [weightedProjection23_diag hA]
    by_cases h : i = 1
    · subst i
      norm_num [weightedProjectionScale23]
      linarith only [hc]
    · simp only [weightedProjectionScale23, h, ite_false]
      nlinarith only [sq_nonneg (projectionCoeff A i)]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 23))) => hp i)
  have hs : (∑ i : Fin 23, (if i = 1 then 23^2*(12167-23*b) else 13^2*12167 : ℤ)) =
      13^2*22*12167+23^2*(12167-23*b) := by
    calc
      _ = ∑ i : Fin 23, (13^2*12167 + (if i = 1 then 23^2*(12167-23*b)-13^2*12167 else 0) : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = 1
        · simp only [h, ite_true]
          ring
        · simp [h]
      _ = _ := by
        simp [Finset.sum_add_distrib]
        ring
  rwa [hs] at hh

-- Exact integer trace reduction for the weighted projection; the threshold
-- is deliberately independent of the parity and spectral arguments.
theorem weightedProjection23_budget {A : ZMatrix 23}
    (t : ℕ) (ht : (∑ i, gram (weightedProjection23 A) i i) ≤ (t : ℤ)) :
    (23 : ℕ)^23*(23^24*13^22)^2*(score A*score A) ≤ t^23 := by
  have hb := integer_trace_bound (by decide : 0 < 23) (weightedProjection23 A)
  have htrR : ((∑ i, gram (weightedProjection23 A) i i : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ ((∑ i, gram (weightedProjection23 A) i i : ℤ) : ℝ) / 23 := by
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (show (0 : ℤ) ≤ ∑ i, gram (weightedProjection23 A) i i by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hm : ((∑ i, gram (weightedProjection23 A) i i : ℤ) : ℝ) / 23 ≤ (t : ℝ)/23 :=
    div_le_div_of_nonneg_right htrR (by norm_num)
  have h := le_trans hb (pow_le_pow_left₀ h0 hm 23)
  rw [weightedProjection23_det, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 23^23)] at h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have hi : (23 : ℤ)^23*(23^24*13^22)^2*(A.det*A.det) ≤ (t : ℤ)^23 := by
    exact_mod_cast (show (23 : ℝ)^23*(23^24*13^22)^2*((A.det : ℝ)*(A.det : ℝ)) ≤ (t : ℝ)^23 by
      calc
        _ = (((23 : ℝ)^24*13^22)*(A.det : ℝ))*(((23 : ℝ)^24*13^22)*(A.det : ℝ))*23^23 := by ring
        _ ≤ _ := h)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at hi
  exact_mod_cast hi

-- The two concrete ceilings use the determinant lattice, not float rounding.
theorem order23_weighted_pair_first_upper {A : ZMatrix 23} (hA : IsSign A)
    (hc : 361 ≤ (projectionCoeff A (1 : Fin 23))^2) :
    score A ≤ 2^22*613960831 := by
  have ht := weightedProjection23_trace hA 361 hc
  have hb := weightedProjection23_budget (A := A) 47280962 (by exact ht)
  rw [score_factor_two hA] at hb ⊢
  by_contra hn
  have hk : 613960832 ≤ score (differenceCore (n := 22) A) := by omega
  have hp := Nat.mul_le_mul_left (2^22) hk
  have hh := Nat.mul_le_mul_left (23^23*(23^24*13^22)^2) (Nat.mul_le_mul hp hp)
  have hbad : (47280962 : ℕ)^23 < 23^23*(23^24*13^22)^2*((2^22*613960832)*(2^22*613960832)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hh hb)) hbad

theorem order23_weighted_pair_upper {A : ZMatrix 23} (hA : IsSign A)
    (i j : Fin 23) (hij : i ≠ j) (hc : 361 ≤ (gram A j i)^2) :
    score A ≤ 2^22*613960831 := by
  obtain ⟨e, he0, he1⟩ := order23_move_pair i j hij
  let B : ZMatrix 23 := A.submatrix e e
  have hB : IsSign B := fun u v => hA (e u) (e v)
  have hdot : rowDot (B 1) (B 0) = rowDot (A j) (A i) := by
    change (∑ k : Fin 23, A (e 1) (e k) * A (e 0) (e k)) = _
    rw [he1, he0]
    exact Equiv.sum_comp e (fun k => A j k * A i k)
  have hcoef : projectionCoeff B (1 : Fin 23) = gram A j i := by
    simpa [projectionCoeff, gram_apply, rowDot] using hdot
  have hb := order23_weighted_pair_first_upper hB (by rw [hcoef]; exact hc)
  have hd : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  simpa only [score, hd] using hb

theorem order23_above_record_pair_square_cap {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) (i j : Fin 23) (hij : i ≠ j) :
    (gram A i j)^2 ≤ 289 := by
  have hh : (gram A i j)^2 < 361 := by
    by_contra hn
    have h := order23_weighted_pair_upper hA j i hij.symm (by omega)
    omega
  have hm : (gram A i j)%2 = 1 := by
    have hd := dot_count (hA i) (hA j)
    change gram A i j = (Fintype.card (Fin 23) : ℤ) - 2 * negCount (A i) - 2 * negCount (A j) + 4 * overlap (A i) (A j) at hd
    norm_num at hd
    omega
  have hlow : -19 < gram A i j := by
    by_contra hn
    have hp := mul_nonneg (show 0 ≤ -gram A i j - 19 by omega) (show 0 ≤ -gram A i j + 19 by omega)
    nlinarith only [hh,hp]
  have hhigh : gram A i j < 19 := by
    by_contra hn
    have hp := mul_nonneg (show 0 ≤ gram A i j - 19 by omega) (show 0 ≤ gram A i j + 19 by omega)
    nlinarith only [hh,hp]
  have hp := mul_nonneg (show 0 ≤ 17 - gram A i j by omega) (show 0 ≤ 17 + gram A i j by omega)
  nlinarith only [hp]

end Hadamard
