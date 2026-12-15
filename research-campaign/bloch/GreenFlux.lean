import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BlochFresh.GreenFlux

/-- T Bᵀ J = J Bᵀ for the Green tensor T of an orientation-preserving
matrix B. The three tensor hypotheses use cleared denominators. -/
theorem stream (a b c d p q r x y : ℝ)
    (h : 0 < a*d-b*c)
    (hp : (a*d-b*c)*p = d^2+b^2)
    (hq : (a*d-b*c)*q = -(a*b+c*d))
    (hr : (a*d-b*c)*r = a^2+c^2) :
    p*(-a*y+c*x)+q*(-b*y+d*x) = -(b*x+d*y) ∧
    q*(-a*y+c*x)+r*(-b*y+d*x) = a*x+c*y := by
  constructor
  · apply mul_left_cancel₀ h.ne'
    rw [mul_add, ← mul_assoc, hp, ← mul_assoc, hq]
    ring
  · apply mul_left_cancel₀ h.ne'
    rw [mul_add, ← mul_assoc, hq, ← mul_assoc, hr]
    ring

/-- The squared dual norm of (T−I) applied to (x,y). -/
theorem forcing (p q r x y : ℝ) (h : p*r-q^2=1) :
    let f := (p-1)*x+q*y
    let g := q*x+(r-1)*y
    r*f^2-2*q*f*g+p*g^2 = (p+r-2)*(x^2+y^2) := by
  dsimp
  calc
    _ = (p+r-2)*(x^2+y^2) +
        (p*r-q^2-1)*((p-2)*x^2+2*q*x*y+(r-2)*y^2) := by ring
    _ = _ := by rw [h]; ring

/-- A cutoff error controlled in both norms vanishes without presupposing
an upper bound on the uncut energy. -/
theorem cutoff (s w h : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (estimate : s^2 ≤ s*w+h*(s+w)) : s ≤ w+2*h := by
  by_contra! bad
  have pos : 0 < s := by linarith
  have bound := mul_pos pos (sub_pos.mpr bad)
  have gap : 0 ≤ h*(s-w) := mul_nonneg hh (by linarith)
  linarith

end BlochFresh.GreenFlux
#print axioms BlochFresh.GreenFlux.stream
#print axioms BlochFresh.GreenFlux.forcing
#print axioms BlochFresh.GreenFlux.cutoff
