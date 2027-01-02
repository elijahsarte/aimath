import LongSpread
import ChainExact
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p q : ℕ}

def Routed (G : SimpleGraph V) (r : V) (p : ℕ) :=
  Forked G r ∨ (TwoLong G r ∧ (Fintype.card V+2 ≤ p ∨
    ((Fintype.card V < p ∨ SplitLong G r) ∧
      ∀ i, Deep G r i → ∃ S : Finset V, Fintype.card V+4 ≤ p+S.card ∧
        ∀ a ∈ S, LongWay G r i a)))

theorem Routed.odd (routes : Routed G r p)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (Q : Config V) (big : p < ceilingMass Q) : Produces G Q (pile r 2) := by
  rcases routes with fork|⟨ways,slack|⟨start,width⟩⟩
  · exact forked_odd fork base Q big
  · exact two_long_odd ways slack base Q big
  exact spread_odd ways start width base Q big

theorem routed_chain_graham [Nonempty I]
    (left : ∀ x, Routed G x p) (right : ∀ t, ∃ k, ExteriorChain k H t)
    (gp : HasPebblingNumber G p) (hq : HasPebblingNumber H q) :
    Sufficient (G □ H) (p*q) := by
  intro C large ⟨x,t⟩
  obtain ⟨_,h⟩ := right t
  have bound := Nat.mul_le_mul_left p (order_le_sufficient hq.1)
  rw [Nat.mul_comm p (Fintype.card I)] at bound
  have b : ∀ D : Config V, p ≤ ∑ i,D i → Solvable G D x := fun D size => gp.1 D size x
  exact h.product b ((left x).odd b) C (bound.trans large)

theorem two_long_product (ways : ∀ x, TwoLong G x)
    (right : ∀ t, ∃ k, ExteriorChain k H t)
    (gp : Sufficient G p) :
    Sufficient (G □ H) (max p (Fintype.card V+2) * Fintype.card I) := by
  intro C large ⟨x,t⟩
  obtain ⟨_,h⟩ := right t
  rw [Nat.mul_comm] at large
  have b : ∀ D : Config V, max p (Fintype.card V+2) ≤ ∑ i,D i → Solvable G D x :=
    fun D size => gp D ((le_max_left _ _).trans size) x
  exact h.product b (two_long_odd (ways x) (le_max_right _ _) b) C large

end Pebbling
#print axioms Pebbling.routed_chain_graham
#print axioms Pebbling.two_long_product
