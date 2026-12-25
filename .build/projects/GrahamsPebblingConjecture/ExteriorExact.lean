import ExteriorBase
namespace Pebbling
open Finset SimpleGraph
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {H : SimpleGraph I} {G : SimpleGraph V} [Nonempty V] [Nonempty I]

theorem exterior_exact (right : ∀ t, ExteriorTest H t (forcedExits H t)) :
    HasPebblingNumber H (Fintype.card I) := by
  constructor
  · intro C large t
    exact exterior_base (right t) C large
  exact fun _ h => order_le_sufficient h

theorem exterior_product_exact
    (left : ∀ r, ExteriorTest G r (forcedExits G r))
    (right : ∀ t, ExteriorTest H t (forcedExits H t)) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  constructor
  · intro C large ⟨r,t⟩
    rw [Nat.mul_comm] at large
    exact radius_exterior (fun i ne far => (left r i ne far).1)
      (exterior_base (left r)) (right t) C large
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

omit [Nonempty V] in
theorem radius_exterior_graham {p q : ℕ}
    (left : ∀ r i, i ≠ r → ¬ G.Adj i r → ∃ w, G.Adj i w ∧ G.Adj w r)
    (right : ∀ t, ExteriorTest H t (forcedExits H t))
    (gp : HasPebblingNumber G p) (hq : HasPebblingNumber H q) :
    Sufficient (G □ H) (p*q) := by
  intro C large ⟨r,t⟩
  have bound := Nat.mul_le_mul_left p (order_le_sufficient hq.1)
  rw [Nat.mul_comm p (Fintype.card I)] at bound
  exact radius_exterior (left r) (fun D size => gp.1 D size r) (right t) C (bound.trans large)

end Pebbling
#print axioms Pebbling.exterior_exact
#print axioms Pebbling.exterior_product_exact
#print axioms Pebbling.radius_exterior_graham
