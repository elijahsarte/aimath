import Init

namespace Hadamard.Pentagon

-- Use signed row weights. Negating all five gives the complement calculation.
def path (a b c d x y z u : Int) :=
  d*(c*(a*b-x*y)-y*z*a)-z*u*(a*b-x*y)

def cycle (a b c d e x y z u v : Int) :=
  e*path a b c d x y z u - u*v*(c*(a*b-x*y)-y*z*a) -
  v*x*(b*c*d-y*z*d-z*u*b) + 2*x*y*z*u*v

-- A fraction-free solve for the last basis vector, valid even at zero pivots.
-- Cyclic shifts give the other four columns.
theorem column (a b c d e x y z u v : Int) :
    let i := -x*(b*c*d-y*z*d-z*u*b) + x*y*z*u
    let j := y*x*(c*d-z*u) - y*z*u*a
    let k := z*u*(a*b-x*y) - z*y*x*d
    let l := -u*(c*(a*b-x*y)-y*z*a) + u*z*y*x
    let m := path a b c d x y z u
    a*i+x*(j+m) = 0 ∧ b*j+y*(i+k) = 0 ∧ c*k+z*(j+l) = 0 ∧
    d*l+u*(k+m) = 0 ∧ e*m+v*(l+i) = cycle a b c d e x y z u v := by
  simp only [cycle, path]
  grind

-- Remove the common clique factor 5^(i+j-2) before evaluating the score.
def twoCliques (i j : Int) :=
  3*cycle (5+i) 6 (5+j) 6 6 i 1 j 1 1 +
    cycle 5 5 5 5 5 (-i) (-j) (-1) (-1) (-1)

theorem formula (i j : Int) :
    twoCliques i j = 18625 + 1965*(i+j) + 152*i*j := by
  unfold twoCliques cycle path
  grind

theorem balance (i j : Int) (gap : j+2 ≤ i) :
    twoCliques i j < twoCliques (i-1) (j+1) := by
  have h : twoCliques (i-1) (j+1) - twoCliques i j = 152*(i-j-1) := by
    rw [formula, formula]
    grind
  omega

theorem maximum23 (i j : Int) (size : i+j = 20) :
    278949737548828125 - 5^18 * twoCliques i j = 5^18 * 152 * (i-10)^2 := by
  have hj : j = 20-i := by omega
  rw [formula, hj]
  grind

end Hadamard.Pentagon
