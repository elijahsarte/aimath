import Init

namespace Hadamard.DoubleStar

def hub (k a b : Int) := 5*a + k*(a-b)
def mass (k a b : Int) := 5*b + k*(a-b)

def minor (k l a b c d : Int) :=
  hub k a b * hub l c d - k*l*a*c

def weight (k l a b c d : Int) :=
  mass k a b * hub l c d + mass l c d * hub k a b -
    k*l*(b*c+d*a+2*(a-b)*(c-d))

-- Leaf contribution plus the inverse quadratic form on the two hub means.
theorem schur (k l a b c d : Int) :
    a*c*weight k l a b c d =
      (b*c+d*a)*minor k l a b c d +
      k*c*hub l c d*(a-b)^2 + l*a*hub k a b*(c-d)^2 -
      2*k*l*a*c*(a-b)*(c-d) := by
  unfold weight minor mass hub
  grind

-- A final disjoint component with determinant r and adjugate sum s.
theorem score (k l a b c d r s z : Int) (ha : 0 < a) (hc : 0 < c)
    (hz : a*c*z = ((4*a*c-b*c-d*a)*r-a*c*s)*minor k l a b c d -
      r*(k*c*hub l c d*(a-b)^2 + l*a*hub k a b*(c-d)^2 -
      2*k*l*a*c*(a-b)*(c-d))) :
    z = (4*minor k l a b c d-weight k l a b c d)*r-minor k l a b c d*s := by
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega : a ≠ 0) (by omega : c ≠ 0))
  rw [hz]
  have := schur k l a b c d
  grind

-- Each row combination evaluates to a multiple of 101 on every
-- admissible profile, but has nonzero residue on the prescribed totals.
theorem obstruction {α : Type} (value : α → Int) (ps : List α) (target : Int)
    (columns : ∀ p ∈ ps, value p % 101 = 0)
    (bad : target % 101 ≠ 0) :
    (ps.map value).sum ≠ target := by
  have total : (ps.map value).sum % 101 = 0 := by
    clear bad
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h := columns p (by simp)
      have t := ih fun q hq => columns q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons]
      omega
  omega

end Hadamard.DoubleStar
