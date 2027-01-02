import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BlochFresh.Harmonic

/-- The disk tail estimate from threefold symmetry and the area bound. -/
theorem tail (f : ℝ) (h : f ≤ 9 * ((233/1000 : ℝ) / (1/2)) ^ 6) :
    f ≤ 922/10000 := by
  exact h.trans (by norm_num)

/-- Test the quadratic comparison on a fixed rational combination
of the two orthogonal modes. The moment and area estimates, and the
variational inequality from the analytic problem, are hypotheses. -/
theorem six_disks (e x y f : ℝ)
    (hx : 1068007/10000000 ≤ x)
    (hy : 1553451/10000000 ≤ y)
    (hf : f ≤ 9 * ((233/1000 : ℝ) / (1/2)) ^ 6)
    (test : ∀ a b : ℝ,
      2*a*x + 2*b*y - a^2*(1+f) - b^2*(1+2*f) ≤ e) :
    5019/1000000 < 3 * (233/1000 : ℝ)^2 * e := by
  have h := test (978/10000) (1311/10000)
  have ht := tail f hf
  linarith only [hx, hy, h, ht]

/-- Scalar upper comparison with the six-disk saving. -/
theorem comparison (cost : ℝ)
    (hc : cost ≤ 105306196/100000000 - 5019/1000000) :
    let t : ℝ := 46417/100000000
    let gain := (2022/1000000)*t - (cost+9/8)*t^2
    (47186165345268178488/100000000000000000000 : ℝ) <
      (471861431508/1000000000000)*(1+gain) := by
  dsimp
  linarith only [hc]

end BlochFresh.Harmonic

#print axioms BlochFresh.Harmonic.tail
#print axioms BlochFresh.Harmonic.six_disks
#print axioms BlochFresh.Harmonic.comparison
