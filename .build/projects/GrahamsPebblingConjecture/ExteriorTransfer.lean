import ExteriorCost
import CodegreePartner
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p q : ℕ}

theorem exterior_transfer (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (S : Finset I) (ht : t ∈ S)
    (via : ∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t)
    (reach : ∀ i ∉ S, ∃ j ∈ S, H.Adj i j)
    (core : ∀ D : Config (V × S), q ≤ ∑ x,D x →
      Solvable (G □ H.induce (S : Set I)) D (r,⟨t,ht⟩))
    (C : Config (V × I)) (size : q+Sᶜ.card*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  have pick (i : I) : ∃ j : S, i ∉ S → H.Adj i j.val := by
    by_cases hi : i ∈ S
    · exact ⟨⟨t,ht⟩,fun h => (h hi).elim⟩
    obtain ⟨j,hj,edge⟩ := reach i hi
    exact ⟨⟨j,hj⟩,fun _ => edge⟩
  choose g ok using pick
  by_contra fail
  exact (not_le_of_gt (omitted_layer_cost_of_unsolved G H S g r ⟨t,ht⟩ C _ _
    size ok core fail)) (exterior_cost base two _ via C fail)

theorem exterior_product (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (S : Finset I) (ht : t ∈ S)
    (via : ∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t)
    (reach : ∀ i ∉ S, ∃ j ∈ S, H.Adj i j)
    (ways : TwoWays (H.induce (S : Set I)) ⟨t,ht⟩)
    (C : Config (V × I)) (size : Fintype.card I*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  apply exterior_transfer base two S ht via reach (q := S.card*p) _ C
  · rw [← Nat.add_mul,add_comm S.card,card_compl_add_card]
    exact size
  intro D big
  exact two_ways_product base two ways D (by simpa using big)

end Pebbling
#print axioms Pebbling.exterior_transfer
#print axioms Pebbling.exterior_product
