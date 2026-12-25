import Init

namespace Hadamard.Cycles

theorem endpoint (d m r y t v w : Int)
    (coupling : d*v = y-r*w) (last : m*v+(5+m)*w = m*t) :
    ((5+m)*d-m*r)*w = m*(d*t-y) := by grind

-- Old response P, coupling vector u, new diagonal (5+m)/m.
-- Test the enlarged solution (z,w) against two extended probes
-- (f,a), (g,t). All old pairings are scaled by d.
theorem border (d m r b x y a t z v w : Int)
    (probe : d*z = b-x*w) (coupling : d*v = y-r*w)
    (last : m*v+(5+m)*w = m*t) :
    d*(((5+m)*d-m*r)*(z+a*w)) =
      ((5+m)*d-m*r)*b+m*(d*a-x)*(d*t-y) := by
  have hw := endpoint d m r y t v w coupling last
  clear coupling last
  grind

-- Closing the cycle replaces the coupling by the sum of both endpoints.
theorem close (d l r c x y b m z left right w : Int)
    (ones : d*z = b-(x+y)*w)
    (first : d*left = x-(l+c)*w)
    (finalRow : d*right = y-(c+r)*w)
    (last : m*(left+right)+(5+m)*w = m) :
    let h := (5+m)*d-m*(l+r+2*c)
    d*(h*(z+w)) = h*b+m*(d-(x+y))^2 := by
  have e := border d m (l+r+2*c) b (x+y) (x+y) 1 1 z (left+right) w
    ones (by grind) (by simpa using last)
  dsimp
  simp only [Int.mul_one, Int.one_mul] at e
  grind

-- Complete the square in the new block sum w. Here q is the old
-- quadratic form and v the coupling evaluated at the old coordinates.
theorem square (d m r q v w : Int) :
    d*(m*q+2*m*v*w+(5+m)*w^2) =
      m*(d*q+2*d*v*w+r*w^2)+((5+m)*d-m*r)*w^2 := by grind

end Hadamard.Cycles
