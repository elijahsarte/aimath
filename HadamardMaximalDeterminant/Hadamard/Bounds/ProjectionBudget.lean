module

public import Hadamard.Bounds.ProjectionBlock
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- A total residual trace budget is stronger than a uniform per-row cap.
theorem residual_trace_budget {n : ℕ} (hn : 0 < n) (A : ZMatrix (n+1))
    (b : ℤ) (hb : (∑ i, gram (projectedTail A) i i) ≤ b) :
    (n : ℝ)^n * ((gram (projectedTail A)).det : ℝ) ≤ (b : ℝ)^n := by
  let G : Matrix (Fin n) (Fin n) ℝ := (gram (projectedTail A)).map (fun x : ℤ => (x : ℝ))
  have hd : G.det = ((gram (projectedTail A)).det : ℝ) := by
    change ((gram (projectedTail A)).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det]
  have ht : G.trace = ((∑ i, gram (projectedTail A) i i : ℤ) : ℝ) := by
    unfold Matrix.trace
    change (∑ i : Fin n, ((gram (projectedTail A) i i : ℤ) : ℝ)) = _
    simp
  have ht0 : 0 ≤ G.trace := by
    rw [ht]
    exact_mod_cast (show (0 : ℤ) ≤ ∑ i, gram (projectedTail A) i i by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have ht1 : G.trace ≤ (b : ℝ) := by rw [ht]; exact_mod_cast hb
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := psd_trace_det_bound hn (rectangular_gram_psd (projectedTail A))
  change G.det ≤ (G.trace / (n : ℝ))^n at h
  have hmean : G.trace / (n : ℝ) ≤ (b : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right ht1 hnR.le
  have hpow := pow_le_pow_left₀ (div_nonneg ht0 hnR.le) hmean n
  have hres := le_trans h hpow
  rw [div_pow, le_div_iff₀ (pow_pos hnR n), hd] at hres
  simpa only [mul_comm] using hres

-- Odd order: a single exceptional correlation costs at least eight extra
-- squared correlation units. For arbitrary matrices this is conditional on
-- the indicated pair; no assumption about other Gram entries is made.
theorem order23_exceptional_trace {A : ZMatrix 23} (hA : IsSign A)
    (hc : 9 ≤ (projectionCoeff A (0 : Fin 22).succ)^2) :
    (∑ i, gram (projectedTail A) i i) ≤ 266984 := by
  have hfirst : gram (projectedTail A) 0 0 ≤ 11960 := by
    change gram (projected A) (0 : Fin 22).succ (0 : Fin 22).succ ≤ _
    rw [projected_diag hA]
    change (23 : ℤ)^3 - 23 * (projectionCoeff A (0 : Fin 22).succ)^2 ≤ 11960
    have hm := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℤ) ≤ 23)
    linarith only [hm]
  have hrest : (∑ i : Fin 21, gram (projectedTail A) i.succ i.succ) ≤ 21*12144 := by
    calc
      _ ≤ ∑ _i : Fin 21, (12144 : ℤ) := Finset.sum_le_sum (fun i _ =>
        projected_tail_diag_odd hA (by decide) i.succ)
      _ = _ := by norm_num
  rw [Fin.sum_univ_succ]
  linarith only [hfirst, hrest]

theorem order23_exceptional_upper {A : ZMatrix 23} (hA : IsSign A)
    (hc : 9 ≤ (projectionCoeff A (0 : Fin 22).succ)^2) :
    score A ≤ 2^22 * 1058960404 := by
  have ht := residual_trace_budget (n := 22) (by decide) A 266984 (order23_exceptional_trace hA hc)
  have hi : (22 : ℤ)^22 * (gram (projectedTail A)).det ≤ (266984 : ℤ)^22 := by exact_mod_cast ht
  have hs := projected_gram_split hA
  rw [gram_det, projected_det] at hs
  change (23 : ℤ)^23 * A.det * ((23 : ℤ)^23 * A.det) =
    (23 : ℤ)^3 * (gram (projectedTail A)).det at hs
  have he : (22 : ℤ)^22 * (23 : ℤ)^46 * (A.det*A.det) ≤ (23 : ℤ)^3 * 266984^22 := by
    calc
      _ = (22 : ℤ)^22 * ((23 : ℤ)^23*A.det * ((23 : ℤ)^23*A.det)) := by ring
      _ = (22 : ℤ)^22 * ((23 : ℤ)^3*(gram (projectedTail A)).det) := by rw [hs]
      _ = (23 : ℤ)^3 * ((22 : ℤ)^22*(gram (projectedTail A)).det) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
  have habs : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← habs] at he
  have h : (22 : ℕ)^22 * 23^46 * (score A * score A) ≤ 23^3 * 266984^22 := by exact_mod_cast he
  rw [score_factor_two hA] at h ⊢
  by_contra hn
  have hk : 1058960405 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (22^22*23^46) (Nat.mul_le_mul hm hm)
  have hbad : (23 : ℕ)^3*266984^22 < 22^22*23^46*((2^22*1058960405)*(2^22*1058960405)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul h)) hbad

end Hadamard
