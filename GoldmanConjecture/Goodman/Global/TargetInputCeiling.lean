module

public import Goodman.Global.TargetInputOrder

@[expose] public section
noncomputable section
namespace Goodman

/-- The relative input-weight growth is bounded above by the adjusted ratio at the initial target. -/
theorem d_target_relative_input_ceiling (p k l n t : ℕ) (hk : 0 < k) (hkl : k ≤ l)
    (hlp : l ≤ p) (hn : p < n) :
    D p k (n+t)*targetAdjustedWeight p l n ≤ targetAdjustedWeight p k n*D p l (n+t) := by
  have hkp : k ≤ p := hkl.trans hlp
  have hl : 0 < l := lt_of_lt_of_le hk hkl
  let m : ℝ := ((n+t : ℕ) : ℝ)
  let A : ℝ := m^2-(k : ℝ)^2
  let B : ℝ := m^2-(l : ℝ)^2
  let X : ℝ := D p k (n+t)*targetAdjustedWeight p l n
  let Y : ℝ := targetAdjustedWeight p k n*D p l (n+t)
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hkm : (k : ℝ) < m := by dsimp only [m]; exact_mod_cast (show k < n+t by omega)
  have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hA : 0 < A := by
    dsimp only [A]
    nlinarith only [mul_pos (sub_pos.mpr hkm) (show 0 < m+(k : ℝ) by linarith only [hkm,show 0 ≤ (k : ℝ) by positivity])]
  have hBA : B ≤ A := by
    dsimp only [A,B]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkl') (show 0 ≤ (l : ℝ)+k by positivity)]
  have hY : 0 ≤ Y := by
    dsimp only [Y,targetAdjustedWeight]
    exact mul_nonneg (mul_nonneg (d_nonneg p k n hkp hn) (by
      nlinarith only [mul_pos (sub_pos.mpr hkn) (show 0 < (n : ℝ)+k by linarith only [hkn,show 0 ≤ (k : ℝ) by positivity])]))
      (d_nonneg p l (n+t) hlp (by omega))
  have he : A*X = B*Y := by
    have h := target_adjusted_cross p k l n t hk hkp hl hlp hn
    unfold targetAdjustedWeight at h
    dsimp only [A,B,X,Y,m,targetAdjustedWeight]
    linear_combination h
  change X ≤ Y
  have hc : A*X ≤ A*Y := by
    calc
      A*X = B*Y := he
      _ ≤ A*Y := mul_le_mul_of_nonneg_right hBA hY
  by_contra hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hA)

end Goodman
end
end
