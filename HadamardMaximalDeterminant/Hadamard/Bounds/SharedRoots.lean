import Init

namespace Hadamard.SharedRoots

def minor (k m c w : Int) := 25*c+5*(k+m)*w
def base (k m c w a f : Int) := minor k m c w*f+25*w*a
def cost (k m c w a f : Int) := (5*c+m*w)*(5*a+k*f)
def mixed (k m c w a f : Int) := 5*(k+m)*c*a+k*m*(c*f+w*a)

-- The integer three-by-three expansion used by direct in shared_roots.py.
theorem cleared (k m c w a f u v x y : Int) :
    let z := w*u-c*v
    let r := w*x-c*y
    let h := 5*c*u+k*z
    let g := 5*c*x+m*r
    let t := f*c*u*x+a*(z*x-c*y*u)
    (h*g-k*m*w*w*u*x)*t-a*(m*h*r*r*u+k*g*z*z*x-2*k*m*w*z*r*u*x) =
      c*c*u*x*((base k m c w a f*u-cost k m c w a f*v)*x -
        (cost m k c w a f*u-mixed k m c w a f*v)*y) := by
  unfold base minor cost mixed
  grind

theorem correlation (k m c w a f : Int) :
    cost k m c w a f * cost m k c w a f -
      base k m c w a f * mixed k m c w a f =
    (25*c*a-k*m*w*f)^2 := by
  unfold base minor cost mixed
  grind

theorem pivot (k m c w : Int) (hk : 0 < k) (hm : 0 < m)
    (hc : 0 < c) (hd : 0 < minor k m c w) : 0 < 5*c+m*w := by
  by_cases h : 0 <= w
  . have := Int.mul_nonneg (Int.le_of_lt hm) h
    omega
  . have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk) (by omega : w <= 0)
    have he : minor k m c w = 5*(5*c+m*w)+5*(k*w) := by unfold minor; grind
    omega

theorem cost_pos (k m c w a f : Int) (hk : 0 < k) (hm : 0 < m)
    (hc : 0 < c) (ha : 0 < a) (hd : 0 < minor k m c w)
    (hs : 0 < base k m c w a f) : 0 < cost k m c w a f := by
  apply Int.mul_pos (pivot k m c w hk hm hc hd)
  have he : minor k m c w*(5*a+k*f) =
      k*base k m c w a f + 25*a*(5*c+m*w) := by
    unfold base minor
    grind
  have hp := Int.mul_pos hk hs
  have hq := Int.mul_pos (show 0 < 25*a by omega) (pivot k m c w hk hm hc hd)
  apply Classical.byContradiction
  intro h
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd) (Int.not_lt.mp h)
  omega

end Hadamard.SharedRoots
