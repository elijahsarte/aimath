module

public import Hadamard.Algebra.Divisibility
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Integer-power AM-GM, with no hypothesis about how the nonnegative list arose.
theorem spectral_product_bound {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ((∑ i, x i) / (n : ℝ))^n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) x (fun _ _ => zero_le_one)
    (by simpa using hnR) (fun i _ => hx i)
  have hroot : (∏ i, x i)^((n : ℝ)⁻¹) ≤ (∑ i, x i) / (n : ℝ) := by
    simpa using h
  have hp : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => hx i)
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hp _) hroot hnR.le
  rw [← Real.rpow_mul hp, inv_mul_cancel₀ hnR.ne', Real.rpow_one, Real.rpow_natCast] at hr
  exact hr

-- A general trace/determinant bound for positive semidefinite real matrices.
theorem psd_trace_det_bound {n : ℕ} (hn : 0 < n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) : G.det ≤ (G.trace / (n : ℝ))^n := by
  have hd : G.det = ∏ i, hG.isHermitian.eigenvalues i := by
    simpa using hG.isHermitian.det_eq_prod_eigenvalues
  have ht : G.trace = ∑ i, hG.isHermitian.eigenvalues i := by
    simpa using hG.isHermitian.trace_eq_sum_eigenvalues
  rw [hd, ht]
  exact spectral_product_bound hn _ hG.eigenvalues_nonneg

-- Lift integer Gram matrices to the real positive semidefinite cone.
theorem real_gram_psd {n : ℕ} (A : ZMatrix n) :
    ((gram A).map (fun x : ℤ => (x : ℝ))).PosSemidef := by
  let R : Matrix (Fin n) (Fin n) ℝ := A.map (fun x : ℤ => (x : ℝ))
  have he : (gram A).map (fun x : ℤ => (x : ℝ)) = R * R.conjTranspose := by
    ext i j
    simp [R, gram_apply, Matrix.mul_apply]
  rw [he]
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.posSemidef_self_mul_conjTranspose R

-- Classical Hadamard bound, squared to avoid square roots and preserve integrality.
theorem hadamard_det_sq_bound {n : ℕ} (hn : 0 < n) {A : ZMatrix n} (hA : IsSign A) :
    A.det * A.det ≤ (n : ℤ)^n := by
  let G : Matrix (Fin n) (Fin n) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hg : G.PosSemidef := real_gram_psd A
  have hd : G.det = (A.det : ℝ) * (A.det : ℝ) := by
    change ((gram A).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det, gram_det, Int.cast_mul]
  have ht : G.trace = (n : ℝ)*(n : ℝ) := by
    unfold Matrix.trace
    change (∑ i : Fin n, ((gram A i i : ℤ) : ℝ)) = _
    simp [gram_diag hA]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h := psd_trace_det_bound hn hg
  rw [hd, ht, mul_div_cancel_right₀ _ hnR] at h
  exact_mod_cast h

theorem score_sq_bound {n : ℕ} (hn : 0 < n) {A : ZMatrix n} (hA : IsSign A) :
    score A * score A ≤ n^n := by
  have h := hadamard_det_sq_bound hn hA
  have h0 : 0 ≤ A.det*A.det := mul_self_nonneg _
  have habs := Int.natAbs_of_nonneg h0
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using habs
  have hc : ((score A * score A : ℕ) : ℤ) ≤ (n : ℤ)^n := by rw [ha]; exact h
  exact_mod_cast hc

-- The classical bound rounded down on the certified determinant lattice.
theorem order23_classical_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22 * 1089457290 := by
  have h := score_sq_bound (by decide : 0 < 23) hA
  rw [score_factor_two hA] at h ⊢
  by_contra hn
  have hk : 1089457291 ≤ score (differenceCore (n := 22) A) := by omega
  have hmul := Nat.mul_le_mul_left (2^22) hk
  have hs := Nat.mul_le_mul hmul hmul
  have hbad : 23^23 < (2^22*1089457291 : ℕ)*(2^22*1089457291) := by decide +kernel
  exact (not_lt_of_ge (le_trans hs h)) hbad

end Hadamard
