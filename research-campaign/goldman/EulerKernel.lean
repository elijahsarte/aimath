import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace GoodmanFresh.EulerKernel

/-- Cleared lower ratio for the preceding two positive majorant terms.
Here a = R_(m-2), b = R_(m-1) and beta = 13/10. -/
theorem previous (p m a b : ℝ) (hp : 2 ≤ p) (hm : p+1 ≤ m)
    (ha : 0 ≤ a)
    (h : 10*(m-1)*b ≤ (10*(m-2)+13*p)*a) :
    10*b ≤ 23*a := by
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 ≤ (23*(m-1) - (10*(m-2)+13*p))*a :=
    mul_nonneg (by linarith) ha
  by_contra! bad
  have h3 := mul_pos h1 (sub_pos.mpr bad)
  linarith

/-- At beta = 13/10 and gamma = 3/50 the negative term forces a
strict improvement on the ratio for the late coefficients. -/
theorem recurrence (p m a b c : ℝ) (hp : 2 ≤ p) (hm : p+1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 < b)
    (h : 10*(m-1)*b ≤ (10*(m-2)+13*p)*a)
    (step : 50*m*c = (50*(m-1)+65*p)*b-62*p*a) :
    m*c < (m+p-1)*b := by
  have h1 := previous p m a b hp hm ha h
  have h2 := mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr h1)
  have h3 := mul_pos (show 0 < p by linarith) hb
  linarith

/-- Propagate the comparison with the smallest Goodman target after
division by the binomial factor in the kernel bound. -/
theorem tailStep (p m a b c u v : ℝ) (hp : 2 ≤ p) (hm : p+1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 < b)
    (h : 10*(m-1)*b ≤ (10*(m-2)+13*p)*a)
    (step : 50*m*c = (50*(m-1)+65*p)*b-62*p*a)
    (target : m*(m+2)*v = (p+m+1)*(m+1)*u)
    (prior : b ≤ u) : c < v := by
  have h1 := recurrence p m a b c hp hm ha hb h step
  have h2 := mul_nonneg (show 0 ≤ m+p-1 by linarith) (sub_nonneg.mpr prior)
  have h3 : m*c < (m+p-1)*u := by linarith
  have h4 := mul_pos (show 0 < m+2 by linarith) (sub_pos.mpr h3)
  have h5 := mul_pos (show 0 < m+3-p by linarith) (show 0 < u by linarith)
  by_contra! bad
  have h6 := mul_nonneg (mul_nonneg (show 0 ≤ m by linarith)
    (show 0 ≤ m+2 by linarith)) (sub_nonneg.mpr bad)
  linarith

end GoodmanFresh.EulerKernel

#print axioms GoodmanFresh.EulerKernel.previous
#print axioms GoodmanFresh.EulerKernel.recurrence
#print axioms GoodmanFresh.EulerKernel.tailStep
