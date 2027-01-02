module

public import Goodman.Global.TargetGrowthIterated

@[expose] public section
noncomputable section

namespace Goodman

/-- The sharp target ratio is attained exactly at the diagonal input. -/
theorem d_target_diagonal_ratio_eq (p n : ℕ) (hp : 0 < p) (hn : p < n) :
    ((n : ℝ)+p)*D p p n / ((n : ℝ)+1-p) = D p p (n+1) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (p : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < ((n : ℝ)+1)^2-(p : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (n : ℝ)+1-p by linarith only [hn'])
      (show 0 < (n : ℝ)+1+p by linarith only [hn',hp'])]
  have hden : 0 < (((n : ℝ)+1)^2-(p : ℝ)^2)*((n : ℝ)-p) :=
    mul_pos hpos (sub_pos.mpr hn')
  have he := d_target_step_identity p p n hp (le_refl p) hn
  have he' := congrArg (fun x : ℝ => x*((n : ℝ)+1-p)) he
  have hg : ((n : ℝ)+1-p)*((n : ℝ)+p+1)*((n : ℝ)^2-(p : ℝ)^2) =
      ((n : ℝ)+p)*((n : ℝ)-p)*(((n : ℝ)+1)^2-(p : ℝ)^2) := by ring
  have hg' := congrArg (fun x : ℝ => x*D p p n) hg
  have hmul : (((n : ℝ)+p)*D p p n-((n : ℝ)+1-p)*D p p (n+1))*
      ((((n : ℝ)+1)^2-(p : ℝ)^2)*((n : ℝ)-p)) = 0 := by
    nlinarith only [he',hg']
  have hzero := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hden)
  apply (div_eq_iff (ne_of_gt (show 0 < (n : ℝ)+1-p by linarith only [hn']))).mpr
  calc
    ((n : ℝ)+p)*D p p n = ((n : ℝ)+1-p)*D p p (n+1) := sub_eq_zero.mp hzero
    _ = D p p (n+1)*((n : ℝ)+1-p) := mul_comm _ _

/-- Exact cumulative growth on the diagonal, for all target offsets. -/
theorem d_target_diagonal_iterated_eq (p n t : ℕ) (hp : 0 < p) (hn : p < n) :
    targetGrowthFactor p n t * D p p n = D p p (n+t) := by
  induction t with
  | zero => simp [targetGrowthFactor]
  | succ t ih =>
    let q : ℝ := (((n+t : ℕ) : ℝ)+p)/(((n+t : ℕ) : ℝ)+1-p)
    change targetGrowthFactor p n (t+1)*D p p n = D p p (n+t+1)
    calc
      targetGrowthFactor p n (t+1)*D p p n = q*(targetGrowthFactor p n t*D p p n) := by
        rw [targetGrowthFactor]
        change (q*targetGrowthFactor p n t)*D p p n = _
        exact mul_assoc _ _ _
      _ = q*D p p (n+t) := by rw [ih]
      _ = (((n+t : ℕ) : ℝ)+p)*D p p (n+t)/(((n+t : ℕ) : ℝ)+1-p) := by
        dsimp only [q]
        ring
      _ = D p p (n+t+1) := d_target_diagonal_ratio_eq p (n+t) hp (by omega)

/-- Cross-multiplied monotonicity of the diagonal-normalized individual weights. -/
theorem d_target_diagonal_normalized_mono (p k n t : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    D p p (n+t)*D p k n ≤ D p p n*D p k (n+t) := by
  have h := mul_le_mul_of_nonneg_left (d_target_iterated_growth p k n t hk hkp hn)
    (d_nonneg p p n (le_refl p) hn)
  rw [← d_target_diagonal_iterated_eq p n t (by omega) hn]
  calc
    (targetGrowthFactor p n t*D p p n)*D p k n =
        D p p n*(targetGrowthFactor p n t*D p k n) := by ring
    _ ≤ D p p n*D p k (n+t) := h

/-- The entire majorant is monotone after cross-normalization by the diagonal. -/
theorem bound_target_diagonal_normalized_mono (p n t : ℕ) (b : ℕ → ℂ) (hp : 0 < p) (hn : p < n) :
    D p p (n+t)*bound p n b ≤ D p p n*bound p (n+t) b := by
  have h := mul_le_mul_of_nonneg_left (bound_target_iterated_growth p n t b hn)
    (d_nonneg p p n (le_refl p) hn)
  rw [← d_target_diagonal_iterated_eq p n t hp hn]
  calc
    (targetGrowthFactor p n t*D p p n)*bound p n b =
        D p p n*(targetGrowthFactor p n t*bound p n b) := by ring
    _ ≤ D p p n*bound p (n+t) b := h

end Goodman
end
end
