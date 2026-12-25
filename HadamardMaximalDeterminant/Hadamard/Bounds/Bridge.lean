import Init

namespace Hadamard.Bridge

-- Closing a path at a root of size m gives both scaled root
-- responses. Use t=0, e=1 for the root probe and t=1, e=1 for ones.
theorem closeRoot (d m r y t e v w : Int)
    (path : d*v = t*y-r*w) (last : m*v+(5+m)*w = m*e) :
    ((5+m)*d-m*r)*w = m*(d*e-t*y) := by grind

-- The only coupled coordinates are the two root sums. The right hand
-- side is scaled by the new determinant, so no fractions are needed.
theorem roots (a c r s x y h w z : Int)
    (det : h = a*c-r*s) (pos : 0 < h)
    (first : a*w = h*x-r*z) (second : c*z = h*y-s*w) :
    w = c*x-r*y ∧ z = a*y-s*x := by
  have hw : h*w = h*(c*x-r*y) := by grind
  have hz : h*z = h*(a*y-s*x) := by grind
  exact ⟨Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos) hw, Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos) hz⟩

-- Total responses on the two sides, including the cross term twice.
theorem response (a c r s x y h w z b f u v left right : Int)
    (det : h = a*c-r*s) (pos : 0 < h) (ha : 0 < a) (hc : 0 < c)
    (first : a*w = h*x-r*z) (second : c*z = h*y-s*w)
    (sumA : a*left = h*b-x*z) (sumC : c*right = h*f-y*w)
    (diagA : a*u = h*b+s*x^2) (diagC : c*v = h*f+r*y^2) :
    left+right = u+v-2*x*y := by
  obtain ⟨hw, hz⟩ := roots a c r s x y h w z det pos first second
  clear first second det
  rw [hz] at sumA
  rw [hw] at sumC
  have hl : left = u-x*y := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt ha)
    rw [Int.mul_sub, sumA, diagA]
    grind
  have hr : right = v-x*y := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hc)
    rw [Int.mul_sub, sumC, diagC]
    grind
  rw [hl, hr]
  grind

-- Split off both root directions. The remaining binary form has
-- positive leading coefficient and determinant proportional to h.
theorem square (a c r s w z : Int) :
    a*(a*s*w^2+2*r*s*w*z+c*r*z^2) =
      s*(a*w+r*z)^2+r*(a*c-r*s)*z^2 := by grind

end Hadamard.Bridge
