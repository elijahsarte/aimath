import PacketRouting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! If a necessary inequality is additive over vertices, independent moves
inside disjoint groups give another necessary inequality. -/

namespace Pebbling

open Finset

variable {V I J : Type*} [DecidableEq V] [Fintype V]

theorem partition_score_necessary {G : SimpleGraph V} {r : V} (C : Config V)
    (groups : Finset I) (owner : V → I) (localStock localResult : I → Config V)
    (covered : ∀ v, owner v ∈ groups)
    (cover : (∑ i ∈ groups, localStock i) ≤ C)
    (routes : ∀ i ∈ groups, Produces G (localStock i) (localResult i))
    (stays : ∀ i ∈ groups, ∀ v, i ≠ owner v → localResult i v = 0)
    (score : V → ℕ → ℕ) (zero : ∀ v, score v 0 = 0) (budget : ℕ)
    (necessary : ∀ D : Config V, ¬Solvable G D r → (∑ v, score v (D v)) ≤ budget)
    (unsolved : ¬Solvable G C r) :
    (∑ i ∈ groups, ∑ v, score v (localResult i v)) ≤ budget := by
  have reach := (Produces.of_le (G := G) cover).trans (Produces.sum groups _ _ routes)
  have failed : ¬Solvable G (∑ i ∈ groups, localResult i) r :=
    fun solve => unsolved (reach.trans solve)
  have bound := necessary _ failed
  rw [sum_comm]
  convert bound using 1
  apply sum_congr rfl
  intro v _
  simp only [Finset.sum_apply]
  rw [sum_eq_single (owner v) (fun i hi hne => by rw [stays i hi v hne, zero])
    (fun h => (h (covered v)).elim)]
  rw [sum_eq_single (owner v) (fun i hi hne => stays i hi v hne)
    (fun h => (h (covered v)).elim)]

theorem combine_partition_scores {G : SimpleGraph V} {r : V} (C : Config V)
    (groups : Finset I) (rows : Finset J) (owner : V → I) (localStock : I → Config V)
    (localResult : J → I → Config V) (score : J → V → ℕ → ℕ) (coefficient budget : J → ℕ)
    (covered : ∀ v, owner v ∈ groups)
    (cover : (∑ i ∈ groups, localStock i) ≤ C)
    (routes : ∀ j ∈ rows, ∀ i ∈ groups, Produces G (localStock i) (localResult j i))
    (stays : ∀ j ∈ rows, ∀ i ∈ groups, ∀ v, i ≠ owner v → localResult j i v = 0)
    (zero : ∀ j ∈ rows, ∀ v, score j v 0 = 0)
    (necessary : ∀ j ∈ rows, ∀ D : Config V, ¬Solvable G D r →
      (∑ v, score j v (D v)) ≤ budget j)
    (unsolved : ¬Solvable G C r) :
    (∑ j ∈ rows, coefficient j * ∑ i ∈ groups, ∑ v, score j v (localResult j i v)) ≤
      ∑ j ∈ rows, coefficient j * budget j := by
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (partition_score_necessary C groups owner localStock _ covered cover
    (routes j hj) (stays j hj) _ (zero j hj) _ (necessary j hj) unsolved)

end Pebbling
