import Init

namespace Hadamard.ThreeRoots

-- Root matrix rows (a,r,q), (r,b,p), (q,p,c).
def minor (a b r : Int) := a*b-r*r

def det (a b c p q r : Int) :=
  minor a b r*c-a*p*p-b*q*q+2*p*q*r

def response (a b c p q r x y z : Int) :=
  minor b c p*x*x + minor a c q*y*y + minor a b r*z*z +
  2*((p*q-c*r)*x*y+(p*r-b*q)*x*z+(q*r-a*p)*y*z)

def score (a b c p q r x y z t : Int) :=
  t*det a b c p q r-response a b c p q r x y z

theorem pivot (a b c p q r : Int) :
    a*det a b c p q r =
      minor (minor a b r) (minor a c q) (a*p-r*q) := by
  unfold det minor
  grind

-- Condense the four by four border on its first diagonal entry.
theorem condense (a b c p q r x y z t : Int) :
    a^2*score a b c p q r x y z t =
      det (minor a b r) (minor a c q) (minor a t x)
        (a*z-q*x) (a*y-r*x) (a*p-r*q) := by
  unfold score response det minor
  grind

-- Eliminate the first two roots together.
theorem last (a b c p q r x y z t : Int) :
    minor a b r * score a b c p q r x y z t =
      det a b c p q r * det a b t y x r -
      (minor a b r*z + (p*r-b*q)*x + (q*r-a*p)*y)^2 := by
  unfold score response det minor
  grind

-- Subtract u times the outer product of (1,0,0,1).
theorem pendant (a b c p q r x y z t u : Int) :
    score (a-u) b c p q r (x-u) y z (t-u) =
      score a b c p q r x y z t -
      u*det b c (a+t-2*x) (q-z) (r-y) p := by
  unfold score response det minor
  grind

-- Change the last coordinate to the difference of root one and the border.
theorem cost_identity (a b c p q r x y z t : Int) :
    det a b c p q r * det b c (a+t-2*x) (q-z) (r-y) p =
      minor b c p * score a b c p q r x y z t +
      (det a b c p q r - minor b c p*x - (p*q-c*r)*y - (p*r-b*q)*z)^2 := by
  unfold score response det minor
  grind

theorem decrease (a b c p q r x y z t u : Int)
    (hm : 0 < minor b c p) (hd : 0 < det a b c p q r)
    (hs : 0 < score a b c p q r x y z t) (hu : 0 < u) :
    score (a-u) b c p q r (x-u) y z (t-u) < score a b c p q r x y z t := by
  have sq (v : Int) : 0 ≤ v^2 := by
    rw [show v^2 = v*v by grind]
    by_cases h : 0 ≤ v
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hc : 0 < det b c (a+t-2*x) (q-z) (r-y) p := by
    apply Classical.byContradiction
    intro hn
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd) (Int.not_lt.mp hn)
    rw [cost_identity] at h
    exact (Int.not_lt.mpr h) (Int.add_pos_of_pos_of_nonneg (Int.mul_pos hm hs) (sq _))
  rw [pendant]
  have := Int.mul_pos hu hc
  omega

end Hadamard.ThreeRoots
