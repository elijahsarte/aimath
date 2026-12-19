import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

namespace Goodman.FixedRadius

theorem absorb {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {loss gap payment error : K}
    (hl : 0 ≤ loss) (hg : 0 ≤ gap)
    (hp : 2 * loss ≤ payment)
    (he : 2 * error ≤ 2 * loss + gap) :
    error ≤ gap + payment := by
  linarith

#print axioms absorb
end Goodman.FixedRadius
