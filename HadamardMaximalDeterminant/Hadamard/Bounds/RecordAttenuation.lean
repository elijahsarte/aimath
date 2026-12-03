module

public import Hadamard.Bounds.RecordTotal
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Exact rank-one attenuation tailored to record-level pruning.
def recordAttenuation23 : ZMatrix 23 := (50 : ℤ) • (1 : ZMatrix 23) + Matrix.of (fun _ _ => -1)
def recordAttenuated23 (A : ZMatrix 23) : ZMatrix 23 := recordAttenuation23 * A

theorem recordAttenuated23_apply (A : ZMatrix 23) (i j : Fin 23) :
    recordAttenuated23 A i j = 50*A i j - columnTotal23 A j := by
  unfold recordAttenuated23 recordAttenuation23
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  change (50 : ℤ) • A i j + (∑ k : Fin 23, (-1) * A k j) = _
  simp only [smul_eq_mul, neg_one_mul, Finset.sum_neg_distrib, columnTotal23, sub_eq_add_neg]

set_option maxRecDepth 8150 in
set_option maxHeartbeats 10000000 in
theorem recordAttenuation23_det : recordAttenuation23.det = (50 : ℤ)^22*27 := by
  let U : Matrix (Fin 23) (Fin 1) ℚ := Matrix.of fun _ _ => 1
  let V : Matrix (Fin 1) (Fin 23) ℚ := Matrix.of fun _ _ => (-1 : ℚ)/50
  let T : Matrix (Fin 23) (Fin 23) ℚ := (50 : ℚ) • (1 + U*V)
  have he : recordAttenuation23.map (fun x : ℤ => (x : ℚ)) = T := by
    have hh : ∀ i j : Fin 23, (recordAttenuation23.map (fun x : ℤ => (x : ℚ))) i j = T i j := by
      intro i
      fin_cases i <;> decide +kernel
    ext i j
    exact hh i j
  have h : (recordAttenuation23.det : ℚ) = (50 : ℚ)^22*27 := by
    rw [Int.cast_det, he]
    unfold T
    rw [Matrix.det_smul, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    decide +kernel
  exact_mod_cast h

theorem recordAttenuated23_trace {A : ZMatrix 23} (hA : IsSign A) :
    (∑ i, gram (recordAttenuated23 A) i i) = 50^2*529+(-77)*totalGram23 A := by
  rw [totalGram23_columns]
  calc
    _ = ∑ i : Fin 23, ∑ j : Fin 23,
        (50^2*(A i j*A i j) + (-100)*(A i j*columnTotal23 A j) + (columnTotal23 A j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [gram_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [recordAttenuated23_apply]
      ring
    _ = ∑ j : Fin 23, ∑ i : Fin 23,
        (50^2*(A i j*A i j) + (-100)*(A i j*columnTotal23 A j) + (columnTotal23 A j)^2) := Finset.sum_comm
    _ = ∑ j : Fin 23, (50^2*23+(-77)*(columnTotal23 A j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      have hs : (∑ i : Fin 23, A i j*A i j) = 23 := by
        calc
          _ = ∑ _i : Fin 23, (1 : ℤ) := Finset.sum_congr rfl (fun i _ => sign_sq (hA i j))
          _ = _ := by norm_num
      have hc : (∑ i : Fin 23, A i j*columnTotal23 A j) = (columnTotal23 A j)^2 := by
        rw [← Finset.sum_mul, pow_two]
        rfl
      have hconst : (∑ _i : Fin 23, (columnTotal23 A j)^2) = 23*(columnTotal23 A j)^2 := by simp
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hc, hconst]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      norm_num

-- High total Gram sum: attenuation controls the full determinant.
theorem order23_record_high_total_upper {A : ZMatrix 23} (hA : IsSign A)
    (ht : 1585 ≤ totalGram23 A) : score A ≤ 2^22*662588352 := by
  have hb := integer_trace_bound (by decide : 0 < 23) (recordAttenuated23 A)
  have hdet : (recordAttenuated23 A).det = ((50 : ℤ)^22*27)*A.det := by
    rw [recordAttenuated23, Matrix.det_mul, recordAttenuation23_det]
  have htr : (∑ i, gram (recordAttenuated23 A) i i) ≤ 1200455 := by
    rw [recordAttenuated23_trace hA]
    linarith only [ht]
  have htrR : ((∑ i, gram (recordAttenuated23 A) i i : ℤ) : ℝ) ≤ 1200455 := by exact_mod_cast htr
  have h0 : (0 : ℝ) ≤ ((∑ i, gram (recordAttenuated23 A) i i : ℤ) : ℝ) / 23 := by
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (show (0 : ℤ) ≤ ∑ i, gram (recordAttenuated23 A) i i by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hm : ((∑ i, gram (recordAttenuated23 A) i i : ℤ) : ℝ) / 23 ≤ (1200455)/23 :=
    div_le_div_of_nonneg_right htrR (by norm_num)
  have h := le_trans hb (pow_le_pow_left₀ h0 hm 23)
  rw [hdet, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 23^23)] at h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have hi : (23 : ℤ)^23*((50 : ℤ)^22*27)^2*(A.det*A.det) ≤ 1200455^23 := by
    exact_mod_cast (show (23 : ℝ)^23*((50 : ℝ)^22*27)^2*((A.det : ℝ)*(A.det : ℝ)) ≤
        1200455^23 by
      calc
        _ = (((50 : ℝ)^22*27)*(A.det : ℝ))*(((50 : ℝ)^22*27)*(A.det : ℝ))*23^23 := by ring
        _ ≤ _ := h)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at hi
  have hn : (23 : ℕ)^23*(50^22*27)^2*(score A*score A) ≤ 1200455^23 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 662588353 ≤ score (differenceCore (n := 22) A) := by omega
  have hp := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (23^23*(50^22*27)^2) (Nat.mul_le_mul hp hp)
  have hbad : (1200455 : ℕ)^23 < 23^23*(50^22*27)^2*((2^22*662588353)*(2^22*662588353)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul hn)) hbad

theorem totalGram23_mod_eight {A : ZMatrix 23} (hA : IsSign A) : totalGram23 A % 8 = 7 := by
  have ho (j : Fin 23) : columnTotal23 A j % 2 = 1 := by
    have he : columnTotal23 A j = 23 - 2 * negCount (fun i : Fin 23 => A i j) := by
      unfold columnTotal23 negCount
      calc
        _ = ∑ i : Fin 23, (1 - 2 * bit (A i j)) := Finset.sum_congr rfl (fun i _ => sign_as_bit (hA i j))
        _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum]
    omega
  have hm (j : Fin 23) : (columnTotal23 A j)^2 % 8 = 1 := oddSquare23_mod_eight _ (ho j)
  have ht (j : Fin 23) : (columnTotal23 A j)^2 = 8*((columnTotal23 A j)^2/8)+1 := by
    have h := hm j
    omega
  have he : totalGram23 A = 8*(∑ j : Fin 23, (columnTotal23 A j)^2/8)+23 := by
    rw [totalGram23_columns]
    calc
      _ = ∑ j : Fin 23, (8*((columnTotal23 A j)^2/8)+1) := Finset.sum_congr rfl (fun j _ => ht j)
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

theorem order23_above_record_total_interval {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) : 87 ≤ totalGram23 A ∧ totalGram23 A ≤ 1583 := by
  refine ⟨order23_above_record_total_min hA hlarge, ?_⟩
  have hm := totalGram23_mod_eight hA
  by_contra hn
  have hh : 1585 ≤ totalGram23 A := by omega
  have hb := order23_record_high_total_upper hA hh
  omega

end Hadamard
