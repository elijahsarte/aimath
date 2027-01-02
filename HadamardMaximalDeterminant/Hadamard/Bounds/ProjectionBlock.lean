module

public import Hadamard.Bounds.Projection
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Positivity is also valid for rectangular integer row arrays.
theorem rectangular_gram_psd {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) :
    ((gram A).map (fun x : ℤ => (x : ℝ))).PosSemidef := by
  let R : Matrix (Fin r) (Fin c) ℝ := A.map (fun x : ℤ => (x : ℝ))
  have he : (gram A).map (fun x : ℤ => (x : ℝ)) = R * R.conjTranspose := by
    ext i j
    simp [R, gram_apply, Matrix.mul_apply]
  rw [he]
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.posSemidef_self_mul_conjTranspose R

-- The first projection really is orthogonal, not merely a trace decrease.
theorem projected_cross_zero {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) (i : Fin n) :
    gram (projected A) i.succ 0 = 0 := by
  let m : ℤ := n+1
  let c : ℤ := rowDot (A i.succ) (A 0)
  have hd : (∑ j, A 0 j * A 0 j) = m := by
    simpa [m, gram_apply] using gram_diag hA 0
  rw [gram_apply]
  calc
    _ = ∑ j : Fin (n+1), (m^2*(A i.succ j*A 0 j) - m*c*(A 0 j*A 0 j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [projected, projectionCoeff, m, c]
      ring
    _ = m^2*c - m*c*m := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, c, rowDot]
    _ = 0 := by ring

-- Remove the first row but keep all columns: the residual Gram is a genuine
-- principal block of the full projected Gram.
def projectedTail {n : ℕ} (A : ZMatrix (n+1)) : Matrix (Fin n) (Fin (n+1)) ℤ :=
  (projected A).submatrix Fin.succ id

theorem projected_tail_gram {n : ℕ} (A : ZMatrix (n+1)) :
    (gram (projected A)).submatrix Fin.succ Fin.succ = gram (projectedTail A) := by
  ext i j
  rfl

-- Exact determinant split, obtained by cofactor expansion of the zero column.
theorem projected_gram_split {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A) :
    (gram (projected A)).det = (n+1 : ℤ)^3 * (gram (projectedTail A)).det := by
  let G := gram (projected A)
  have h00 : G 0 0 = (n+1 : ℤ)^3 := by
    change gram (projected A) 0 0 = _
    rw [projected_diag hA]
    simp [projectionCoeff]
  have hcol (i : Fin n) : G i.succ 0 = 0 := projected_cross_zero hA i
  change G.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : (∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * G i.succ 0 *
      (G.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hcol i, mul_zero, zero_mul]
  rw [hz, add_zero, h00]
  simp [G, projected_tail_gram]

-- A reusable trace inequality for the residual Gram, with arbitrary nonnegative
-- per-row norm cap. This is a first block determinant (Fischer-style) bridge.
theorem projected_tail_det_bound {n : ℕ} (hn : 0 < n) (A : ZMatrix (n+1))
    (b : ℤ)
    (hdiag : ∀ i : Fin n, gram (projectedTail A) i i ≤ b) :
    (gram (projectedTail A)).det ≤ b^n := by
  let G : Matrix (Fin n) (Fin n) ℝ := (gram (projectedTail A)).map (fun x : ℤ => (x : ℝ))
  have hd : G.det = ((gram (projectedTail A)).det : ℝ) := by
    change ((gram (projectedTail A)).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det]
  have ht : G.trace ≤ (n : ℝ)*(b : ℝ) := by
    unfold Matrix.trace
    change (∑ i : Fin n, ((gram (projectedTail A) i i : ℤ) : ℝ)) ≤ _
    calc
      _ ≤ ∑ _i : Fin n, (b : ℝ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast hdiag i)
      _ = _ := by simp
  have ht0 : 0 ≤ G.trace := by
    unfold Matrix.trace
    change (0 : ℝ) ≤ ∑ i : Fin n, ((gram (projectedTail A) i i : ℤ) : ℝ)
    apply Finset.sum_nonneg
    intro i _
    exact_mod_cast (show (0 : ℤ) ≤ gram (projectedTail A) i i by
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := psd_trace_det_bound hn (rectangular_gram_psd (projectedTail A))
  change G.det ≤ (G.trace / (n : ℝ))^n at h
  have hmean : G.trace / (n : ℝ) ≤ (b : ℝ) := (div_le_iff₀ hnR).2 (by
    rw [mul_comm]
    exact ht)
  have hp := pow_le_pow_left₀ (div_nonneg ht0 hnR.le) hmean n
  have hres := le_trans h hp
  rw [hd] at hres
  exact_mod_cast hres

-- Every residual row has squared length at most m³-m in odd order.
theorem projected_tail_diag_odd {n : ℕ} {A : ZMatrix (n+1)} (hA : IsSign A)
    (ho : (n+1)%2 = 1) (i : Fin n) :
    gram (projectedTail A) i i ≤ (n+1 : ℤ)^3-(n+1 : ℤ) := by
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
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ (n+1 : ℤ) by omega)
  have he : gram (projectedTail A) i i = gram (projected A) i.succ i.succ := rfl
  rw [he, projected_diag hA]
  linarith only [hmul]

-- All positive odd orders above one: exact split followed by AM-GM only
-- on the residual subspace, rather than all rows simultaneously.
theorem odd_projected_block_bound {n : ℕ} (hn : 0 < n) {A : ZMatrix (n+1)}
    (hA : IsSign A) (ho : (n+1)%2 = 1) :
    ((n+1 : ℤ)^(n+1)*A.det)^2 ≤
      (n+1 : ℤ)^3 * ((n+1 : ℤ)^3-(n+1 : ℤ))^n := by
  have ht := projected_tail_det_bound hn A _ (projected_tail_diag_odd hA ho)
  have hs := projected_gram_split hA
  rw [gram_det, projected_det] at hs
  rw [pow_two, hs]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg (by omega) _)

-- The exact first-row factor is no longer included in the residual AM-GM.
theorem order23_block_projected_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22 * 1067016081 := by
  have hb := odd_projected_block_bound (n := 22) (by decide) hA (by decide)
  have hi : (23 : ℤ)^46 * (A.det*A.det) ≤ (23 : ℤ)^3 * 12144^22 := by
    calc
      _ = ((23 : ℤ)^23*A.det)^2 := by ring
      _ ≤ _ := hb
  have habs : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← habs] at hi
  have h : (23 : ℕ)^46 * (score A * score A) ≤ (23 : ℕ)^3 * 12144^22 := by exact_mod_cast hi
  rw [score_factor_two hA] at h ⊢
  by_contra hnot
  have hk : 1067016082 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (23^46) (Nat.mul_le_mul hm hm)
  have hbad : (23 : ℕ)^3*12144^22 < 23^46*((2^22*1067016082)*(2^22*1067016082)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul h)) hbad

end Hadamard
