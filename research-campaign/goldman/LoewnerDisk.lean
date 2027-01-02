import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- OpenAI Codex. The differential disk estimate at a single driving atom. -/
namespace GoodmanResearch.LoewnerDisk

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def speed (r x : K) := (1+r)*(1+r^2-2*r*x)+r*(1-r^2)
def horiz (r x : K) := 1+r^2+2*r*(2*x^2-1)-2*r*(1+r)*x
def vert (r x y : K) := 2*r*(2*x-1-r)*y

theorem difference (r x y : K) (unit : x^2+y^2=1) :
    speed r x ^ 2 - (horiz r x ^ 2 + vert r x y ^ 2) =
    4*r*y^2*(1-r)*(r^2+r+2) := by
  unfold speed horiz vert
  rw [mul_pow, show y^2=1-x^2 by linarith]
  ring

theorem disk (r x y : K) (hr : 0 ≤ r) (ht : r < 1) (unit : x^2+y^2=1) :
    0 < speed r x ∧ horiz r x ^ 2 + vert r x y ^ 2 ≤ speed r x ^ 2 := by
  have hy := sq_nonneg y
  have hx : x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
  constructor
  · have h₁ : 0 < 1+r := by linarith
    have h₂ : 0 < 1+r-2*r*x := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hx)]
    unfold speed
    nlinarith [mul_pos h₁ h₂]
  · have h₃ : 0 ≤ 4*r*y^2*(1-r)*(r^2+r+2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hy) (by linarith))
        (by nlinarith [sq_nonneg r])
    exact sub_nonneg.mp ((difference r x y unit).symm ▸ h₃)

theorem support (r x y u v : K) (hr : 0 ≤ r) (ht : r < 1)
    (unit : x^2+y^2=1) (dir : u^2+v^2=1) :
    u*horiz r x + v*vert r x y ≤ speed r x := by
  obtain ⟨pos, norm⟩ := disk r x y hr ht unit
  have bound : (u*horiz r x + v*vert r x y)^2 ≤ speed r x ^ 2 := by
    have id : (u*horiz r x + v*vert r x y)^2 + (v*horiz r x - u*vert r x y)^2 =
        (u^2+v^2)*(horiz r x ^ 2 + vert r x y ^ 2) := by ring
    rw [dir, one_mul] at id
    linarith [sq_nonneg (v*horiz r x - u*vert r x y)]
  nlinarith [sq_nonneg (u*horiz r x + v*vert r x y - speed r x)]

#print axioms difference
#print axioms disk
#print axioms support
end GoodmanResearch.LoewnerDisk
