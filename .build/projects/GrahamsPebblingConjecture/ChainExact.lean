import ExteriorChain
namespace Pebbling
open Finset SimpleGraph
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {H : SimpleGraph I} {G : SimpleGraph V} {t : I} {r : V} {p : ℕ}

theorem ExteriorChain.base {k : ℕ} (test : ExteriorChain k H t)
    (C : Config I) (size : Fintype.card I ≤ ∑ z,C z) : Solvable H C t := by
  let K : SimpleGraph Unit := ⊥
  have base : ∀ D : Config Unit, 1 ≤ ∑ z,D z → Solvable K D () := by
    intro D h
    apply Produces.of_le
    rintro ⟨⟩
    simpa [pile] using h
  let A : Config (Unit × I) := fun z => C z.2
  have sol := test.product base (radius_odd (fun i ne => (ne (Subsingleton.elim _ _)).elim) base) A (by simpa [A,Fintype.sum_prod_type] using size)
  have project : ∀ ⦃x y : Unit × I⦄, (K □ H).Adj x y →
      x.2 = y.2 ∨ H.Adj x.2 y.2 := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ edge
    exact Or.inr (boxProd_adj_right.mp edge)
  have hit := Produces.map_allowing_collapse Prod.snd project sol
  have same : pushConfig Prod.snd A = C := by
    ext i
    simp [pushConfig,A,Fintype.sum_prod_type,Finset.sum_apply,pile]
  rw [same,push_pile] at hit
  exact hit


theorem chain_product_exact [Nonempty V] [Nonempty I]
    (left : ∀ r, ∃ k, ExteriorChain k G r)
    (right : ∀ t, ∃ k, ExteriorChain k H t) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  constructor
  · intro C large ⟨r,t⟩
    obtain ⟨_,l⟩ := left r
    obtain ⟨_,h⟩ := right t
    rw [Nat.mul_comm] at large
    exact h.product l.base (radius_odd l.radius l.base) C large
  intro q hq
  simpa only [Fintype.card_prod] using order_le_sufficient hq

theorem chain_graham [Nonempty I] {q : ℕ}
    (left : ∀ r i, i ≠ r → ¬ G.Adj i r → ∃ w, G.Adj i w ∧ G.Adj w r)
    (right : ∀ t, ∃ k, ExteriorChain k H t)
    (gp : HasPebblingNumber G p) (hq : HasPebblingNumber H q) :
    Sufficient (G □ H) (p*q) := by
  intro C large ⟨r,t⟩
  obtain ⟨_,h⟩ := right t
  have bound := Nat.mul_le_mul_left p (order_le_sufficient hq.1)
  rw [Nat.mul_comm p (Fintype.card I)] at bound
  have b : ∀ D : Config V, p ≤ ∑ i,D i → Solvable G D r := fun D size => gp.1 D size r
  exact h.product b (radius_odd (left r) b) C (bound.trans large)

end Pebbling
#print axioms Pebbling.ExteriorChain.base
#print axioms Pebbling.chain_product_exact
#print axioms Pebbling.chain_graham
