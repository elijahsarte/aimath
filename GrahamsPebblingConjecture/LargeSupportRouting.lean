import PacketRouting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count the excess on a disconnected occupied subgraph when each site
outside the target component has a two-edge entry into it. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem small_fringe_solves_core {G : SimpleGraph V} {C : Config V} {r : V}
    (core fringe : Finset V) (separate : Disjoint core fringe)
    (path : ∀ u ∈ core, ∃ p : G.Walk u r, p.IsPath ∧ ∀ v ∈ p.support.dropLast, v ∈ core)
    (occupied : ∀ u ∈ core, 1 ≤ C u)
    (entry : ∀ x ∈ fringe, ∃ z a, G.Adj x z ∧ G.Adj z a ∧ a ∈ core)
    (surplus : 2 * fringe.card < (∑ v ∈ core, (C v - 1)) + ∑ v ∈ fringe, (C v - 1)) :
    Solvable G C r := by
  by_cases pair : ∃ u ∈ core, 2 ≤ C u
  · obtain ⟨u, inside, spare⟩ := pair
    obtain ⟨p, simple, stays⟩ := path u inside
    exact occupied_walk_solves p simple spare (fun v hv => occupied v (stays v hv))
  push Not at pair
  have empty : (∑ v ∈ core, (C v - 1)) = 0 := by
    exact sum_eq_zero (fun v hv => by have := pair v hv; omega)
  have stack : ∃ x ∈ fringe, 4 ≤ C x := by
    by_contra! small
    have bound : (∑ v ∈ fringe, (C v - 1)) ≤ 2 * fringe.card := by
      calc
        _ ≤ ∑ _v ∈ fringe, 2 := sum_le_sum (fun v hv => by have := small v hv; omega)
        _ = _ := by simp [Nat.mul_comm]
    omega
  obtain ⟨x, outside, four⟩ := stack
  obtain ⟨z, a, first, second, inside⟩ := entry x outside
  obtain ⟨p, simple, stays⟩ := path a inside
  exact stack_crosses_hole first second p simple four
    (fun hx => disjoint_left.mp separate (stays x hx) outside)
    (fun v hv => occupied v (stays v hv))

/-- At a swept vertex, its stock above the reserved baseline and the
incoming packets are bounded by twice its outgoing packets plus the
budget left at that vertex. Parent weights pay for all outgoing packets. -/
theorem weighted_pebble_balance [Fintype V] (parent : V → V)
    (weight excess sent budget : V → ℕ) (positive : ∀ v, 1 ≤ weight v)
    (parent_cost : ∀ u, 2 * weight u * sent u ≤ weight (parent u) * sent u)
    (local_budget : ∀ v, excess v + ∑ u, (if parent u = v then sent u else 0) ≤
      2 * sent v + budget v) :
    ∑ v, excess v ≤ ∑ v, weight v * budget v := by
  classical
  have combined := sum_le_sum (s := univ) (fun v _ =>
    Nat.mul_le_mul_left (weight v) (local_budget v))
  simp only [mul_add, sum_add_distrib] at combined
  have incoming : (∑ v, weight v * ∑ u, (if parent u = v then sent u else 0)) =
      ∑ u, weight (parent u) * sent u := by
    simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    simp
  rw [incoming] at combined
  have paid : (∑ v, weight v * (2 * sent v)) ≤ ∑ v, weight (parent v) * sent v := by
    apply sum_le_sum
    intro v _
    calc
      weight v * (2 * sent v) = 2 * weight v * sent v := by ac_rfl
      _ ≤ _ := parent_cost v
  have base : (∑ v, excess v) ≤ ∑ v, weight v * excess v := by
    exact sum_le_sum (fun v _ => by simpa using Nat.mul_le_mul_right (excess v) (positive v))
  omega

end Pebbling
