module

public import Hadamard.Bounds.NonTemplate
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Exact rank-one boost tailored to the parity-variance dichotomy.
def eighthBoost23 : ZMatrix 23 := (32 : ℤ) • (1 : ZMatrix 23) + Matrix.of (fun _ _ => 1)
def eighthBoosted23 (A : ZMatrix 23) : ZMatrix 23 := eighthBoost23 * A

theorem eighthBoosted23_apply (A : ZMatrix 23) (i j : Fin 23) :
    eighthBoosted23 A i j = 32*A i j + columnTotal23 A j := by
  unfold eighthBoosted23 eighthBoost23
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  change (32 : ℤ) • A i j + (∑ k : Fin 23, 1 * A k j) = _
  simp only [smul_eq_mul, one_mul, columnTotal23]

set_option maxRecDepth 8115 in
set_option maxHeartbeats 10000000 in
theorem eighthBoost23_det : eighthBoost23.det = (32 : ℤ)^22*55 := by
  let U : Matrix (Fin 23) (Fin 1) ℚ := Matrix.of fun _ _ => 1
  let V : Matrix (Fin 1) (Fin 23) ℚ := Matrix.of fun _ _ => (1 : ℚ)/32
  let T : Matrix (Fin 23) (Fin 23) ℚ := (32 : ℚ) • (1 + U*V)
  have he : eighthBoost23.map (fun x : ℤ => (x : ℚ)) = T := by
    have hh : ∀ i j : Fin 23, (eighthBoost23.map (fun x : ℤ => (x : ℚ))) i j = T i j := by
      intro i
      fin_cases i <;> decide +kernel
    ext i j
    exact hh i j
  have h : (eighthBoost23.det : ℚ) = (32 : ℚ)^22*55 := by
    rw [Int.cast_det, he]
    unfold T
    rw [Matrix.det_smul, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    decide +kernel
  exact_mod_cast h

theorem eighthBoosted23_trace {A : ZMatrix 23} (hA : IsSign A) :
    (∑ i, gram (eighthBoosted23 A) i i) = 32^2*529+87*totalGram23 A := by
  rw [totalGram23_columns]
  calc
    _ = ∑ i : Fin 23, ∑ j : Fin 23,
        (32^2*(A i j*A i j) + 64*(A i j*columnTotal23 A j) + (columnTotal23 A j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [gram_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [eighthBoosted23_apply]
      ring
    _ = ∑ j : Fin 23, ∑ i : Fin 23,
        (32^2*(A i j*A i j) + 64*(A i j*columnTotal23 A j) + (columnTotal23 A j)^2) := Finset.sum_comm
    _ = ∑ j : Fin 23, (32^2*23+87*(columnTotal23 A j)^2) := by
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

-- Low total Gram energy: the boosted trace controls the full determinant.
theorem order23_eighth_low_total_upper {A : ZMatrix 23} (hA : IsSign A)
    (ht : totalGram23 A ≤ 183) : score A ≤ 2^22*884447039 := by
  have hb := integer_trace_bound (by decide : 0 < 23) (eighthBoosted23 A)
  have hdet : (eighthBoosted23 A).det = ((32 : ℤ)^22*55)*A.det := by
    rw [eighthBoosted23, Matrix.det_mul, eighthBoost23_det]
  have htr : (∑ i, gram (eighthBoosted23 A) i i) ≤ (32 : ℤ)^2*529+87*183 := by
    rw [eighthBoosted23_trace hA]
    linarith only [ht]
  have htrR : ((∑ i, gram (eighthBoosted23 A) i i : ℤ) : ℝ) ≤ (32 : ℝ)^2*529+87*183 := by exact_mod_cast htr
  have h0 : (0 : ℝ) ≤ ((∑ i, gram (eighthBoosted23 A) i i : ℤ) : ℝ) / 23 := by
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (show (0 : ℤ) ≤ ∑ i, gram (eighthBoosted23 A) i i by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hm : ((∑ i, gram (eighthBoosted23 A) i i : ℤ) : ℝ) / 23 ≤ ((32 : ℝ)^2*529+87*183)/23 :=
    div_le_div_of_nonneg_right htrR (by norm_num)
  have h := le_trans hb (pow_le_pow_left₀ h0 hm 23)
  rw [hdet, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 23^23)] at h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have hi : (23 : ℤ)^23*((32 : ℤ)^22*55)^2*(A.det*A.det) ≤ (32^2*529+87*183)^23 := by
    exact_mod_cast (show (23 : ℝ)^23*((32 : ℝ)^22*55)^2*((A.det : ℝ)*(A.det : ℝ)) ≤
        (32^2*529+87*183)^23 by
      calc
        _ = (((32 : ℝ)^22*55)*(A.det : ℝ))*(((32 : ℝ)^22*55)*(A.det : ℝ))*23^23 := by ring
        _ ≤ _ := h)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at hi
  have hn : (23 : ℕ)^23*(32^22*55)^2*(score A*score A) ≤ (32^2*529+87*183)^23 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 884447040 ≤ score (differenceCore (n := 22) A) := by omega
  have hp := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (23^23*(32^22*55)^2) (Nat.mul_le_mul hp hp)
  have hbad : (32^2*529+87*183 : ℕ)^23 < 23^23*(32^22*55)^2*((2^22*884447040)*(2^22*884447040)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul hn)) hbad

end Hadamard
