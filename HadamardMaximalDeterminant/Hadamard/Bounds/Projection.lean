module

public import Hadamard.Bounds.Spectral
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- A trace bound for arbitrary integer matrices, including nonsign matrices.
theorem integer_trace_bound {m : ℕ} (hm : 0 < m) (B : ZMatrix m) :
    (B.det : ℝ) * (B.det : ℝ) ≤
      (((∑ i, gram B i i : ℤ) : ℝ) / (m : ℝ))^m := by
  let G : Matrix (Fin m) (Fin m) ℝ := (gram B).map (fun x : ℤ => (x : ℝ))
  have hd : G.det = (B.det : ℝ) * (B.det : ℝ) := by
    change ((gram B).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det, gram_det, Int.cast_mul]
  have ht : G.trace = ((∑ i, gram B i i : ℤ) : ℝ) := by
    unfold Matrix.trace
    change (∑ i : Fin m, ((gram B i i : ℤ) : ℝ)) = _
    simp
  have h := psd_trace_det_bound hm (real_gram_psd B)
  change G.det ≤ (G.trace / (m : ℝ))^m at h
  rwa [hd, ht] at h

-- Scale by the order; subtract the exact projection onto row zero from other rows.
def projectionCoeff {n : ℕ} (A : ZMatrix (n+1)) (i : Fin (n+1)) : ℤ :=
  if i = 0 then 0 else rowDot (A i) (A 0)

def projected {n : ℕ} (A : ZMatrix (n+1)) : ZMatrix (n+1) :=
  Matrix.of (fun i j => (n+1 : ℤ) * A i j - projectionCoeff A i * A 0 j)

-- Determinant accounting uses only integer row operations and row scaling.
theorem projected_det {n : ℕ} (A : ZMatrix (n+1)) :
    (projected A).det = (n+1 : ℤ)^(n+1) * A.det := by
  let s : Fin (n+1) → ℤ := fun i => if i = 0 then 1 else (n+1 : ℤ)
  let t : Fin (n+1) → ℤ := fun i => if i = 0 then (n+1 : ℤ) else 1
  let c : Fin (n+1) → ℤ := fun i => -projectionCoeff A i
  let C : ZMatrix (n+1) := Matrix.of (fun i j => s i * A i j)
  let B : ZMatrix (n+1) := Matrix.of (fun i j => C i j + c i * C 0 j)
  have hBC : B.det = C.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c, projectionCoeff])
    intro i j
    rfl
  have hP : projected A = Matrix.of (fun i j => t i * B i j) := by
    ext i j
    by_cases hi : i = 0
    · subst i
      simp [projected, B, C, s, t, c, projectionCoeff]
    · simp [projected, B, C, s, t, c, hi, sub_eq_add_neg, neg_mul]
  have hs : (∏ i : Fin (n+1), s i) = (n+1 : ℤ)^n := by
    rw [Fin.prod_univ_succ]
    simp [s]
  have ht : (∏ i : Fin (n+1), t i) = (n+1 : ℤ) := by
    rw [Fin.prod_univ_succ]
    simp [t]
  calc
    (projected A).det = (∏ i, t i) * B.det := by
      rw [hP]
      exact Matrix.det_mul_column t B
    _ = (n+1 : ℤ)^(n+1) * A.det := by
      rw [hBC, ht, show C.det = (∏ i, s i) * A.det from Matrix.det_mul_column s A, hs, pow_succ]
      ring

-- Exact norm after a single projection. First row is left unprojected.
theorem projected_diag {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) (i : Fin (n+1)) :
    gram (projected A) i i = (n+1 : ℤ)^3 - (n+1 : ℤ) * (projectionCoeff A i)^2 := by
  let m : ℤ := n+1
  let c : ℤ := projectionCoeff A i
  have hdot : c * rowDot (A i) (A 0) = c^2 := by
    by_cases hi : i = 0
    · simp [c, projectionCoeff, hi]
    · simp [c, projectionCoeff, hi, pow_two]
  have hd1 : (∑ j, A i j * A i j) = m := by
    simpa [m, gram_apply] using gram_diag hA i
  have hd0 : (∑ j, A 0 j * A 0 j) = m := by
    simpa [m, gram_apply] using gram_diag hA 0
  rw [gram_apply]
  change (∑ j : Fin (n+1), (m * A i j - c * A 0 j) * (m * A i j - c * A 0 j)) = m^3 - m*c^2
  calc
    _ = ∑ j : Fin (n+1), (m^2*(A i j*A i j) - 2*m*c*(A i j*A 0 j) + c^2*(A 0 j*A 0 j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = m^2*m - 2*m*c*rowDot (A i) (A 0) + c^2*m := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd1, hd0, rowDot]
    _ = m^3 - m*c^2 := by
      calc
        _ = m^2*m - 2*m*(c*rowDot (A i) (A 0)) + c^2*m := by ring
        _ = _ := by rw [hdot]; ring

-- All noninitial correlations are nonzero at odd order.
theorem projected_trace_odd {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A)
    (ho : (n+1)%2 = 1) :
    (∑ i, gram (projected A) i i) ≤ (n+1 : ℤ) * ((n+1 : ℤ)^3 - n) := by
  let m : ℤ := n+1
  have hm : 0 ≤ m := by dsimp [m]; omega
  have h0 : gram (projected A) 0 0 = m^3 := by
    rw [projected_diag hA]
    simp [projectionCoeff, m]
  have hrest (i : Fin n) : gram (projected A) i.succ i.succ ≤ m^3-m := by
    have hnz : projectionCoeff A i.succ ≠ 0 := by
      have h := odd_order_no_orthogonality (hA i.succ) (hA 0) (by simpa using ho)
      simpa [projectionCoeff] using h
    have hs : 1 ≤ (projectionCoeff A i.succ)^2 := by
      have hh : projectionCoeff A i.succ ≤ -1 ∨ 1 ≤ projectionCoeff A i.succ := by omega
      rcases hh with hh | hh
      · have hp := mul_nonneg (show 0 ≤ -projectionCoeff A i.succ-1 by omega) (show 0 ≤ -projectionCoeff A i.succ+1 by omega)
        nlinarith only [hp]
      · have hp := mul_nonneg (show 0 ≤ projectionCoeff A i.succ-1 by omega) (show 0 ≤ projectionCoeff A i.succ+1 by omega)
        nlinarith only [hp]
    have hmul := mul_le_mul_of_nonneg_left hs hm
    rw [projected_diag hA]
    change m^3-m*(projectionCoeff A i.succ)^2 ≤ m^3-m
    linarith only [hmul]
  rw [Fin.sum_univ_succ, h0]
  have hsum : (∑ i : Fin n, gram (projected A) i.succ i.succ) ≤ ∑ _i : Fin n, (m^3-m) :=
    Finset.sum_le_sum (fun i _ => hrest i)
  have hsum' : (∑ i : Fin n, gram (projected A) i.succ i.succ) ≤ (n : ℤ)*(m^3-m) := by
    simpa [mul_sub] using hsum
  change m^3 + (∑ i : Fin n, gram (projected A) i.succ i.succ) ≤ m*(m^3-n)
  calc
    _ ≤ m^3 + (n : ℤ)*(m^3-m) := add_le_add le_rfl hsum'
    _ = _ := by dsimp [m]; ring

-- Unrestricted order-23 bound, with exact integer rounding on the determinant lattice.
theorem order23_projected_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22 * 1067016995 := by
  have ht := projected_trace_odd (n := 22) hA (by decide)
  have htr : ((∑ i, gram (projected A) i i : ℤ) : ℝ) ≤ (23 : ℝ)*12145 := by
    norm_num at ht ⊢
    exact_mod_cast ht
  have h := integer_trace_bound (by decide : 0 < 23) (projected A)
  have hav : ((∑ i, gram (projected A) i i : ℤ) : ℝ) / 23 ≤ 12145 := by linarith
  have hav0 : 0 ≤ ((∑ i, gram (projected A) i i : ℤ) : ℝ) / 23 := by
    apply div_nonneg _ (by norm_num)
    have hsum : (0 : ℤ) ≤ ∑ i, gram (projected A) i i := by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
    exact_mod_cast hsum
  have hp := pow_le_pow_left₀ hav0 hav 23
  have hb := le_trans h hp
  have hdet := projected_det (n := 22) A
  rw [hdet, Int.cast_mul, Int.cast_pow] at hb
  have habs : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have hi : (23 : ℤ)^46 * (A.det*A.det) ≤ (12145 : ℤ)^23 := by
    exact_mod_cast (show ((23 : ℝ)^46) * ((A.det : ℝ)*(A.det : ℝ)) ≤ (12145 : ℝ)^23 by
      calc
        _ = ((23 : ℝ)^23 * (A.det : ℝ))*((23 : ℝ)^23 * (A.det : ℝ)) := by ring
        _ ≤ _ := by
          convert hb using 1
          norm_num)
  rw [← habs] at hi
  have hn : (23 : ℕ)^46 * (score A * score A) ≤ (12145 : ℕ)^23 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 1067016996 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hs := Nat.mul_le_mul_left (23^46) (Nat.mul_le_mul hm hm)
  have hbad : (12145 : ℕ)^23 < 23^46 * ((2^22*1067016996)*(2^22*1067016996)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hs hn)) hbad

end Hadamard
