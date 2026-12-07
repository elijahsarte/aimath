import Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Pairs at omitted vertices can augment the excess on a connected core.
The proof keeps one pebble at every initially occupied core vertex. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem eight_pebbles_split {G : SimpleGraph V} {x z u v : V}
    (first : G.Adj x z) (left : G.Adj z u) (right : G.Adj z v) :
    Produces G (pile x 8) (pile u 1 + pile v 1) := by
  have stock : pile z 2 + pile z 2 = pile z 4 := by
    ext w
    by_cases hw : w = z <;> simp [pile, hw]
  have dispatch := (Produces.move left).add (Produces.move right)
  rw [stock] at dispatch
  exact (Produces.pairs first 4).trans dispatch

/-- If each omitted vertex has an edge into the core, one packet costs at most two excess pebbles.
An occupied core retains its baseline throughout. -/
theorem feed_core_excess_at_least {G : SimpleGraph V} (C : Config V) (core outside : Finset V)
    (separate : Disjoint core outside) (f : V → V)
    (arrive : ∀ x ∈ outside, f x ∈ core ∧ G.Adj x (f x))
    (occupied : ∀ v ∈ core, 1 ≤ C v)
    (goal : ℕ) (mass : 2 * goal - 1 ≤ (∑ v ∈ core, (C v - 1)) + ∑ v ∈ outside, (C v - 1)) :
    ∃ D : Config V, Produces G C D ∧ (∀ v ∈ core, 1 ≤ D v) ∧
      goal ≤ ∑ v ∈ core, (D v - 1) := by
  let keep : Config V := fun v => if v ∈ core then C v else 0
  let sent : Config V := ∑ x ∈ outside, pile (f x) (C x / 2)
  have input : keep + (∑ x ∈ outside, pile x (C x)) ≤ C := by
    intro v
    have singles : (∑ x ∈ outside, pile x (C x) v) = if v ∈ outside then C v else 0 := by
      simp [pile]
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [singles]
    by_cases inside : v ∈ core
    · have absent : v ∉ outside := fun h => disjoint_left.mp separate inside h
      simp [keep, inside, absent]
    · by_cases h : v ∈ outside <;> simp [keep, inside, h]
  have ship (x : V) (hx : x ∈ outside) :
      Produces G (pile x (C x)) (pile (f x) (C x / 2)) := by
    apply Produces.trans _ (Produces.pairs (arrive x hx).2 (C x / 2))
    apply Produces.of_le
    intro v
    by_cases hv : v = x <;> simp [pile, hv]
    omega
  have transfer := Produces.sum outside _ _ ship
  have gained : (∑ v ∈ core, sent v) = ∑ x ∈ outside, C x / 2 := by
    simp only [sent, Finset.sum_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    simp [pile, (arrive x hx).1]
  have excess : (∑ v ∈ core, ((keep + sent) v - 1)) =
      (∑ v ∈ core, (C v - 1)) + ∑ v ∈ core, sent v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    simp only [Pi.add_apply, keep, hv, ite_true]
    have := occupied v hv
    omega
  have pay : (∑ v ∈ outside, (C v - 1)) ≤ 2 * (∑ v ∈ outside, C v / 2) := by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun v _ => by omega)
  refine ⟨keep + sent, (Produces.of_le input).trans
    ((Produces.of_le (le_refl keep)).add transfer), ?_, ?_⟩
  · intro v hv
    simpa only [Pi.add_apply, keep, hv, ite_true] using
      (occupied v hv).trans (Nat.le_add_right _ (sent v))
  · rw [excess, gained]
    omega


/-- Five excess pebbles can leave at least three on an occupied core. -/
theorem feed_core_excess {G : SimpleGraph V} (C : Config V) (core outside : Finset V)
    (separate : Disjoint core outside) (f : V → V)
    (arrive : ∀ x ∈ outside, f x ∈ core ∧ G.Adj x (f x))
    (occupied : ∀ v ∈ core, 1 ≤ C v)
    (mass : 5 ≤ (∑ v ∈ core, (C v - 1)) + ∑ v ∈ outside, (C v - 1)) :
    ∃ D : Config V, Produces G C D ∧ (∀ v ∈ core, 1 ≤ D v) ∧
      3 ≤ ∑ v ∈ core, (D v - 1) :=
  feed_core_excess_at_least C core outside separate f arrive occupied 3 mass
end Pebbling
