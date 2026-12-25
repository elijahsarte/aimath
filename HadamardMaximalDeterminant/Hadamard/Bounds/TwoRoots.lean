import Init

namespace Hadamard.TwoRoots

-- Symmetric border with rows (a,c,x), (c,b,y), (x,y,t).
def minor (a b c : Int) := a*b-c*c

def score (a b c x y t : Int) :=
  t*minor a b c - b*x*x - a*y*y + 2*c*x*y

theorem eliminate (a b c x y t : Int) :
    a*score a b c x y t =
      minor a b c * (a*t-x*x) - (a*y-c*x)^2 := by
  unfold score minor
  grind

theorem swap (a b c x y t : Int) :
    score a b c x y t = score b a c y x t := by
  unfold score minor
  grind

-- A left pendant subtracts u times the outer product of (1,0,1).
def cost (a b c x y t : Int) := b*(a+t-2*x)-(c-y)^2

theorem pendant (a b c x y t u : Int) :
    score (a-u) b c (x-u) y (t-u) =
      score a b c x y t - u*cost a b c x y t := by
  unfold score minor cost
  grind

theorem both (a b c x y t u v : Int) :
    score (a-u) (b-v) c (x-u) (y-v) (t-u-v) =
      score a b c x y t - u*cost a b c x y t - v*cost b a c y x t +
      u*v*(a+b+t+2*c-2*x-2*y) := by
  unfold score cost minor
  grind

theorem cost_identity (a b c x y t : Int) :
    minor a b c * cost a b c x y t =
      b*score a b c x y t + (minor a b c-b*x+c*y)^2 := by
  unfold score minor cost
  grind

private theorem square (z : Int) : 0 ≤ z^2 := by
  rw [show z^2 = z*z by grind]
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cost_pos (a b c x y t : Int) (hb : 0 < b)
    (hm : 0 < minor a b c) (hs : 0 < score a b c x y t) :
    0 < cost a b c x y t := by
  have h := cost_identity a b c x y t
  have hp := Int.mul_pos hb hs
  have hn := square (minor a b c-b*x+c*y)
  apply Classical.byContradiction
  intro he
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (Int.not_lt.mp he)
  omega

end Hadamard.TwoRoots
