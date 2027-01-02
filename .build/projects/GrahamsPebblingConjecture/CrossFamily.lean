import CrossLayerRoute
import CrossSubset
import CheapPartner

namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} {p : ℕ}

def CrossFamily (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ t, RootCodegree G t 2 ∨ ∃ z, Nonempty (CrossLayers G t z)

theorem CrossFamily.route (h : CrossFamily G) (t : V) (D : Config V) :
    ∃ k, Produces G D (pile t k) ∧
      (∑ x,D x) ≤ max (Fintype.card V-1+4*k) (7+8*k) := by
  rcases h t with near|⟨z,⟨layers⟩⟩
  · obtain ⟨k,go,small⟩ := cheap_extract (near.cheap le_rfl) D
    exact ⟨k,go,by omega⟩
  exact layers.route D

theorem CrossFamily.sufficient (h : CrossFamily G) (large : 8 ≤ Fintype.card V) :
    Sufficient G (Fintype.card V) := by
  intro C size t
  obtain ⟨k,go,b⟩ := h.route t C
  refine go.trans (.of_le ?_)
  intro x
  by_cases e : x = t <;> simp [pile,e]; omega

theorem CrossFamily.product (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (base : Sufficient H p)
    (ratio : 7*(Fintype.card I-1) ≤ (Fintype.card V-8)*(p-Fintype.card I)+
      min (Fintype.card V-8) (4*(p-1)))
    (order : Fintype.card I ≤ p) :
    Sufficient (G □ H) (Fintype.card V*p) :=
  cross_credit_four large h.route base ratio order

theorem CrossFamily.local_product (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (base : Sufficient H p) (L : I → I → ℕ)
    (localPay : ∀ t i, Solvable H (pile i (L t i + 1)) t)
    (budget : ∀ t (S : Finset I), (Fintype.card V-1)*Fintype.card I + 4*(p-1) +
      4*min (p-1) (∑ i ∈ S, L t i) + 1 ≤ Fintype.card V*p + (Fintype.card V-8)*S.card) :
    Sufficient (G □ H) (Fintype.card V*p) :=
  cross_subset h.route base L localPay budget large

end Pebbling
#print axioms Pebbling.CrossFamily.sufficient
#print axioms Pebbling.CrossFamily.product
#print axioms Pebbling.CrossFamily.local_product
