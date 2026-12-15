import PentagonQuarter
import PentagonOddFork
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}
theorem pentagon_closed (f : Row.Frame H t)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (large : 2 ≤ p) :
    let P := 5*p+max (p/2) ((6*p+12*Fintype.card V)/35)
    (∀ C : Config (V × I), P ≤ ∑ y, C y → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), P < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  have n := order_le_rooted_sufficient r base
  constructor
  · exact pentagon_quarter_order base two f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab
      f.jt f.cover
  · intro C size
    exact pentagon_odd_fraction f base two C (by omega) (by omega) size

end Pebbling
#print axioms Pebbling.pentagon_closed
