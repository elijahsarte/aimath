import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- OpenAI Codex. Scalar comparison after the boundary centroid estimate. -/
namespace GoodmanFresh.Centroid

theorem gap (p k n : ℝ) (hk : 0 < k) (hkp : k ≤ p) (hn : p < n) :
    2*n*(n+p)/(n^2-k^2) - ((p+k)/p + (p+k)/(n-k)) =
      (p-k)*(n+p+k)/(p*(n+k)) := by
  have hp : 0 < p := by linarith
  have hm : 0 < n-k := by linarith
  have hs : 0 < n+k := by linarith
  rw [show n^2-k^2=(n-k)*(n+k) by ring]
  field_simp
  ring

theorem strict_column (p k n : ℝ) (hk : 0 < k) (hkp : k < p) (hn : p < n) :
    (p+k)/p + (p+k)/(n-k) < 2*n*(n+p)/(n^2-k^2) := by
  apply sub_pos.mp
  rw [gap p k n hk hkp.le hn]
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

#print axioms gap
#print axioms strict_column
end GoodmanFresh.Centroid
