import Init

namespace BlochFresh

def cubic (a b c d x y : Rat) :=
  a*x^3 + 3*b*x^2*y + 3*c*x*y^2 + d*y^3

/-- The two squared angular displacements in homogeneous coordinates. -/
theorem joint (m n h e f x y b c : Rat)
    (hb : 3*b = 2*m*e*(h+e)+n*(h+f)^2)
    (hc : 3*c = m*(h+e)^2+2*n*f*(h+f)) :
    m*x*(h*y+e*(x+y))^2 + n*y*(h*x+f*(x+y))^2 =
      cubic (m*e^2) b c (n*f^2) x y := by
  unfold cubic
  rw [hb, hc]
  grind

/-- Midpoint subdivision with the common denominator cleared. -/
theorem splitLeft (a b c d x y : Rat) :
    8 * cubic a b c d (x+y) y =
    cubic (8*a) (4*(a+b)) (2*(a+2*b+c)) (a+3*b+3*c+d) x (2*y) := by
  unfold cubic
  grind

theorem splitRight (a b c d x y : Rat) :
    8 * cubic a b c d x (x+y) =
    cubic (a+3*b+3*c+d) (2*(b+2*c+d)) (4*(c+d)) (8*d) (2*x) y := by
  unfold cubic
  grind

theorem bound (a b c d x y M : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    cubic a b c d x y ≤ M*(x+y)^3 := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right ha (Rat.pow_nonneg (n := 3) hx)
  have h₂ := Rat.mul_le_mul_of_nonneg_right hb (Rat.mul_nonneg (Rat.pow_nonneg (n := 2) hx) hy)
  have h₃ := Rat.mul_le_mul_of_nonneg_right hc (Rat.mul_nonneg hx (Rat.pow_nonneg (n := 2) hy))
  have h₄ := Rat.mul_le_mul_of_nonneg_right hd (Rat.pow_nonneg (n := 3) hy)
  unfold cubic
  grind

end BlochFresh
