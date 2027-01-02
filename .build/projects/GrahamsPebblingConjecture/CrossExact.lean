import CrossTightRoute
import OddPartner
import CodegreeExact
import TwoWaysOdd

namespace Pebbling
open SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}

theorem CrossFamily.oddBound (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (r : V) : OddBound G r (Fintype.card V) :=
  ⟨fun D a => h.sufficient (by omega) D a r, h.odd_two large r⟩

theorem CrossFamily.exact_partner [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (partner : ∀ t, OddPartner H t (Fintype.card I)) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) :=
  OddPartner.exact partner (h.oddBound large)

theorem CrossFamily.exact_codegree [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (deg : ∀ t, RootCodegree H t 2) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  apply h.exact_partner large
  intro t W _ _ K r p b
  rw [Nat.mul_comm]
  exact ⟨two_ways_product b.one b.two (deg t).ways, two_ways_odd b.one b.two (deg t).ways⟩

end Pebbling
#print axioms Pebbling.CrossFamily.exact_partner
#print axioms Pebbling.CrossFamily.exact_codegree
