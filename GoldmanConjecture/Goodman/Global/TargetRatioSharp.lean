module

public import Goodman.Global.TenNearUniform

@[expose] public section
noncomputable section

namespace Goodman

/-- Exact difference of the cross-multiplied target growth ratios. -/
theorem target_ratio_cross_gap (p k n : ℝ) :
    (n+1-p)*(n+p+1)*(n^2-k^2) - (n+p)*(n-p)*((n+1)^2-k^2) =
      (p-k)*(p+k)*(2*n+1) := by ring

/-- All targets grow at least as fast as the diagonal input weight. -/
theorem d_target_sharp_growth (p k n : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    ((n : ℝ)+p)*D p k n ≤ ((n : ℝ)+1-p)*D p k (n+1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
  have hn' : (p : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < ((n : ℝ)+1)^2-(k : ℝ)^2 := by
    nlinarith only [mul_pos (show 0 < (n : ℝ)+1-k by linarith only [hkp',hn'])
      (show 0 < (n : ℝ)+1+k by linarith only [hkp',hn',hk'])]
  have hden : 0 < (((n : ℝ)+1)^2-(k : ℝ)^2)*((n : ℝ)-p) :=
    mul_pos hpos (sub_pos.mpr hn')
  have hg : 0 ≤ ((p : ℝ)-k)*((p : ℝ)+k)*(2*(n : ℝ)+1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hkp') (by linarith only [hkp',hk']))
      (by linarith only [hkp',hn',hk'])
  have hcross : ((n : ℝ)+p)*((n : ℝ)-p)*(((n : ℝ)+1)^2-(k : ℝ)^2) ≤
      ((n : ℝ)+1-p)*((n : ℝ)+p+1)*((n : ℝ)^2-(k : ℝ)^2) := by
    nlinarith only [target_ratio_cross_gap (p : ℝ) (k : ℝ) (n : ℝ),hg]
  have he := d_target_step_identity p k n hk hkp hn
  push_cast at he
  have he' := congrArg (fun x : ℝ => x*((n : ℝ)+1-p)) he
  have hh := mul_le_mul_of_nonneg_right hcross (d_nonneg p k n hkp hn)
  by_contra h
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hden
  nlinarith only [he',hh,ht]

/-- Division form of the sharp target-growth lower bound. -/
theorem d_target_sharp_ratio (p k n : ℕ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    ((n : ℝ)+p)*D p k n / ((n : ℝ)+1-p) ≤ D p k (n+1) := by
  have hn' : (p : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ (show 0 < (n : ℝ)+1-p by linarith only [hn'])).mpr
  calc
    ((n : ℝ)+p)*D p k n ≤ ((n : ℝ)+1-p)*D p k (n+1) := d_target_sharp_growth p k n hk hkp hn
    _ = D p k (n+1)*((n : ℝ)+1-p) := mul_comm _ _

end Goodman
end
end
