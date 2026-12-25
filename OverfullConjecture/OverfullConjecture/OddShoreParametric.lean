import Std

namespace OverfullCuts

-- Linear combination of the two deficiency bounds, abstracting the
-- repeated products so the proof uses only Presburger arithmetic.
theorem oddShoreParametricLinear
    (r j U X Y AA AR D : Nat)
    (lower : U + r ≤ 2 * X + D)
    (general : D + 2 ≤ 2 * r + 2 * j)
    (shore : D + Y ≤ 2 * j + AA)
    (expand : X + AA = AR) :
    U + 2 ≤ r + 2 * j + 2 * X ∧
    U + Y + r + AA ≤ 2 * j + 2 * AR := by
  omega

-- Algebraic consequence of the general deficiency upper bound and the
-- k-vertex odd-shore upper bound. The graph-theoretic hypotheses remain
-- informal in the accompanying research note.
theorem oddShoreParametricBounds
    (r a j C D : Nat)
    (hr : 4 ≤ r) (ha : a ≤ r) (haPos : 1 ≤ a)
    (lower : (r - 2) * C + r ≤ 2 * (a * (r - a)) + D)
    (general : D + 2 ≤ 2 * r + 2 * j)
    (shore : D + (a - 1) * C ≤ 2 * j + a * a) :
    (r - 2) * C + 2 ≤ r + 2 * j + 2 * (a * (r - a)) ∧
    (r + a - 3) * C + r + a * a ≤ 2 * j + 2 * (a * r) := by
  have hcoeff : (r - 2) + (a - 1) = r + a - 3 := by omega
  have hsum : (r - 2) * C + (a - 1) * C = (r + a - 3) * C := by
    calc
      (r - 2) * C + (a - 1) * C = ((r - 2) + (a - 1)) * C := by
        rw [Nat.add_mul]
      _ = (r + a - 3) * C := by rw [hcoeff]
  have hexpand : a * (r - a) + a * a = a * r := by
    calc
      a * (r - a) + a * a = a * ((r - a) + a) := by rw [← Nat.mul_add]
      _ = a * r := by rw [Nat.sub_add_cancel ha]
  have core := oddShoreParametricLinear r j ((r - 2) * C)
    (a * (r - a)) ((a - 1) * C) (a * a) (a * r) D lower general shore hexpand
  constructor
  · exact core.1
  · simpa only [hsum] using core.2

end OverfullCuts

#print axioms OverfullCuts.oddShoreParametricLinear
#print axioms OverfullCuts.oddShoreParametricBounds
