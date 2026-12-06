module

public import Goodman.Global.TargetAdjustedGrowth

@[expose] public section
noncomputable section
namespace Goodman

/-- The quadratic cross gap is nonnegative when both indices increase. -/
theorem target_input_order_gap (m n k l : ℝ) :
    (n^2-k^2)*(m^2-l^2)-(m^2-k^2)*(n^2-l^2) =
      (m^2-n^2)*(l^2-k^2) := by ring

/-- Smaller input indices grow at least as fast in relative weight as larger inputs. -/
theorem d_target_relative_input_order (p k l n t : ℕ) (hk : 0 < k) (hkl : k ≤ l)
    (hlp : l ≤ p) (hn : p < n) :
    D p k n * D p l (n+t) ≤ D p k (n+t) * D p l n := by
  have hkp : k ≤ p := hkl.trans hlp
  have hl : 0 < l := lt_of_lt_of_le hk hkl
  let m : ℝ := ((n+t : ℕ) : ℝ)
  let A : ℝ := (m^2-(k : ℝ)^2)*((n : ℝ)^2-(l : ℝ)^2)
  let B : ℝ := ((n : ℝ)^2-(k : ℝ)^2)*(m^2-(l : ℝ)^2)
  let X : ℝ := D p k (n+t)*D p l n
  let Y : ℝ := D p k n*D p l (n+t)
  have hmn : (n : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (show n ≤ n+t by omega)
  have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hln : (l : ℝ) < n := by exact_mod_cast (show l < n by omega)
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hms : 0 ≤ m^2-(n : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmn) (show 0 ≤ m+(n : ℝ) by dsimp only [m]; positivity)]
  have hls : 0 ≤ (l : ℝ)^2-(k : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkl') (show 0 ≤ (l : ℝ)+k by positivity)]
  have hAB : A ≤ B := by
    dsimp only [A,B]
    nlinarith only [target_input_order_gap m n k l,mul_nonneg hms hls]
  have hmk : (k : ℝ) < m := hkn.trans_le hmn
  have hA : 0 < A := by
    dsimp only [A]
    apply mul_pos
    · nlinarith only [mul_pos (sub_pos.mpr hmk) (show 0 < m+(k : ℝ) by linarith only [hmk,show 0 ≤ (k : ℝ) by positivity])]
    · nlinarith only [mul_pos (sub_pos.mpr hln) (show 0 < (n : ℝ)+l by linarith only [hln,show 0 ≤ (l : ℝ) by positivity])]
  have hY : 0 ≤ Y := mul_nonneg (d_nonneg p k n hkp hn) (d_nonneg p l (n+t) hlp (by omega))
  have he : A*X = B*Y := by
    have h := target_adjusted_cross p k l n t hk hkp hl hlp hn
    unfold targetAdjustedWeight at h
    dsimp only [A,B,X,Y,m]
    linear_combination h
  change Y ≤ X
  have hc : A*Y ≤ A*X := by
    calc
      A*Y ≤ B*Y := mul_le_mul_of_nonneg_right hAB hY
      _ = A*X := he.symm
  by_contra hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hA)

end Goodman
end
end
