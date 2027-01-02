import ChainOdd
import ThreeLong
namespace Pebbling
open Finset SimpleGraph
universe u

structure OddBound {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) (p : ℕ) : Prop where
  one : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r
  two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2)

def OddPartner {I : Type u} [Fintype I] [DecidableEq I] (H : SimpleGraph I) (t : I) (q : ℕ) :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {p : ℕ},
    OddBound G r p → OddBound (G □ H) (r,t) (p*q)

variable {V I J : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {G : SimpleGraph V} {H : SimpleGraph I} {K : SimpleGraph J}
    {r : V} {t : I} {s : J} {p q k : ℕ}

theorem ExteriorChain.partner (chain : ExteriorChain k H t) : OddPartner H t (Fintype.card I) := by
  intro V ft de G r p h
  rw [mul_comm]
  exact ⟨chain.product h.one h.two,chain.odd h.one h.two⟩

theorem OddBound.map (h : OddBound G r p) (f : G →g H) (bij : Function.Bijective f) :
    OddBound H (f r) p := by
  have eq (C : Config I) : pushConfig f (C ∘ f) = C := by
    ext y
    simp only [pushConfig,Finset.sum_apply]
    change (∑ x, pile (f x) (C (f x)) y) = C y
    rw [show (∑ x, pile (f x) (C (f x)) y) = ∑ z, pile z (C z) y from
      Equiv.sum_comp (Equiv.ofBijective f bij) (fun z => pile z (C z) y)]
    simp [pile]
  constructor
  · intro C big
    have mass : (∑ z,(C ∘ f) z) = ∑ z,C z := Equiv.sum_comp (Equiv.ofBijective f bij) C
    have win := (h.one (C ∘ f) (mass.symm ▸ big)).map f
    rw [eq,push_pile] at win
    exact win
  intro C big
  have mass : ceilingMass (C ∘ f) = ceilingMass C :=
    Equiv.sum_comp (Equiv.ofBijective f bij) (fun z => (C z+1)/2)
  have win := (h.two (C ∘ f) (by rwa [mass])).map f
  rw [eq,push_pile] at win
  exact win

theorem OddPartner.product (left : OddPartner H t q) (right : OddPartner K s k) :
    OddPartner (H □ K) (t,s) (q*k) := by
  intro V ft de G r p h
  let f : ((G □ H) □ K) →g (G □ (H □ K)) := {
    toFun := Equiv.prodAssoc V I J
    map_rel' := by
      rintro ⟨⟨x,i⟩,j⟩ ⟨⟨y,a⟩,b⟩ (e|e)
      · obtain ⟨e,rfl⟩ := e
        rcases e with ⟨xy,rfl⟩|⟨ia,rfl⟩
        · exact Or.inl ⟨xy,rfl⟩
        exact Or.inr ⟨Or.inl ⟨ia,rfl⟩,rfl⟩
      obtain ⟨jb,eq⟩ := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Or.inr ⟨Or.inr ⟨jb,rfl⟩,rfl⟩ }
  rw [← mul_assoc]
  exact (right (left h)).map f (Equiv.prodAssoc V I J).bijective

theorem OddPartner.graham [Nonempty I] (partner : ∀ i, OddPartner H i (Fintype.card I))
    (base : ∀ x, OddBound G x p) (hq : HasPebblingNumber H q) : Sufficient (G □ H) (p*q) := by
  intro C big ⟨x,i⟩
  exact (partner i (base x)).one C ((Nat.mul_le_mul_left _ (order_le_sufficient hq.1)).trans big)

theorem OddPartner.exact [Nonempty V] [Nonempty I]
    (partner : ∀ i, OddPartner H i (Fintype.card I))
    (base : ∀ x, OddBound G x (Fintype.card V)) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  constructor
  · intro C big ⟨x,i⟩
    exact (partner i (base x)).one C big
  intro q hq
  simpa only [Fintype.card_prod] using order_le_sufficient hq
end Pebbling
#print axioms Pebbling.ExteriorChain.partner
#print axioms Pebbling.OddPartner.product
#print axioms Pebbling.OddPartner.graham
#print axioms Pebbling.OddPartner.exact
