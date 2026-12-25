import CodegreePartner
import CodegreeClique
import CheapClique

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I}

omit [DecidableEq V] [Fintype V] in
theorem RootCodegree.ways {r : V} (deg : RootCodegree G r 2) : TwoWays G r := by
  intro i ne far
  obtain ⟨A,size,good⟩ := deg i ne far
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp size
  exact ⟨a,b,ab,(good a ha).2.symm,(good b hb).2.symm,
    (good a ha).1.symm,(good b hb).1.symm⟩

theorem codegree_product_exact [Nonempty V] [Nonempty I]
    (left : ∀ r, RootCodegree G r 2) (right : ∀ t, RootCodegree H t 2) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  constructor
  · intro C large ⟨r,t⟩
    rw [Nat.mul_comm] at large
    exact two_ways_product ((left r).base le_rfl)
      (cheap_dense_double le_rfl ((left r).cheap le_rfl) (left r).fan.double)
      (right t).ways C large
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

theorem codegree_graham [Nonempty V] [Nonempty I] {p q : ℕ}
    (left : ∀ r, RootCodegree G r 2) (right : ∀ t, RootCodegree H t 2)
    (gp : HasPebblingNumber G p) (hq : HasPebblingNumber H q) :
    Sufficient (G □ H) (p*q) := by
  intro C large
  exact (codegree_product_exact left right).1 C
    ((Nat.mul_le_mul (order_le_sufficient gp.1) (order_le_sufficient hq.1)).trans large)

end Pebbling
#print axioms Pebbling.codegree_product_exact
#print axioms Pebbling.codegree_graham
