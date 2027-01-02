import CrossOddEight

namespace Pebbling
open SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}

theorem CrossFamily.oddBoundEight (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (r : V) : OddBound G r (Fintype.card V) :=
  ⟨fun D a => h.sufficient (by omega) D a r, h.oddEight large r⟩

theorem CrossFamily.exact_partner_eight [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (partner : ∀ t, OddPartner H t (Fintype.card I)) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) :=
  OddPartner.exact partner (h.oddBoundEight large)

theorem CrossFamily.exact_codegree_eight [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (deg : ∀ t, RootCodegree H t 2) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  apply h.exact_partner_eight large
  intro t W _ _ K r p b
  rw [Nat.mul_comm]
  exact ⟨two_ways_product b.one b.two (deg t).ways, two_ways_odd b.one b.two (deg t).ways⟩

end Pebbling
#print axioms Pebbling.CrossFamily.exact_partner_eight
#print axioms Pebbling.CrossFamily.exact_codegree_eight
