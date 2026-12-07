import MovePlans
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A fringe weight may double toward an embedded core whose order suffices
to reach its target. This gives an exact integer weight inequality. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem stock_weight_add (w : V → ℕ) (C : Config V) (v : V) (n : ℕ) :
    (∑ u, w u * (C + pile v n) u) = (∑ u, w u * C u) + w v * n := by
  simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, pile, mul_ite]

theorem core_weight_necessary {G : SimpleGraph V} {r : V} (core : Finset V) (root_mem : r ∈ core)
    (w : V → ℕ) (peak : ℕ) (root_zero : w r = 0)
    (core_peak : ∀ v ∈ core, v ≠ r → w v = peak)
    (toward : ∀ v ∉ core, 0 < w v → ∃ u, G.Adj v u ∧ 2 * w v ≤ w u)
    (core_sufficient : ∀ D : Config V, core.card ≤ ∑ v ∈ core, D v → Solvable G D r)
    (C : Config V) (unsolved : ¬Solvable G C r) :
    ∑ v, w v * C v ≤ ∑ v, w v := by
  generalize magnitude : (∑ v, C v) = mass
  induction mass using Nat.strong_induction_on generalizing C with
  | ind m ih =>
    by_cases pair : ∃ v ∉ core, 0 < w v ∧ 2 ≤ C v
    · obtain ⟨v, outside, positive, available⟩ := pair
      obtain ⟨u, edge, doubles⟩ := toward v outside positive
      let rest := Function.update C v (C v - 2)
      let after := rest + pile u 1
      have start : rest + pile v 2 = C := by
        ext z
        by_cases hz : z = v
        · subst z
          simp [rest, pile, Nat.sub_add_cancel available]
        · simp [rest, pile, hz]
      have transfer : Produces G C after := by
        have step := (Produces.of_le (G := G) (le_refl rest)).add (Produces.move edge)
        rwa [start] at step
      have no : ¬Solvable G after r := fun finish => unsolved (transfer.trans finish)
      have afterMass : (∑ z, after z) < m := by
        have before := stock_weight_add (fun _ => 1) rest v 2
        have next := stock_weight_add (fun _ => 1) rest u 1
        rw [start] at before
        simp only [one_mul] at before next
        rw [magnitude] at before
        change (∑ z, (rest + pile u 1) z) < m
        omega
      have before := stock_weight_add w rest v 2
      have next := stock_weight_add w rest u 1
      rw [start] at before
      have bound := ih (∑ z, after z) afterMass after no rfl
      change ∑ z, w z * (rest + pile u 1) z ≤ ∑ z, w z at bound
      rw [next] at bound
      rw [before]
      omega
    · have enough : (∑ v ∈ core, C v) < core.card := by
        by_contra! holds
        exact unsolved (core_sufficient C holds)
      have weights : (∑ v ∈ core, w v) = (core.card - 1) * peak := by
        rw [← sum_erase_add core w root_mem, root_zero, add_zero]
        calc
          _ = ∑ _v ∈ core.erase r, peak := sum_congr rfl (fun v hv =>
            core_peak v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
          _ = _ := by simp [card_erase_of_mem root_mem]
      have central : (∑ v ∈ core, w v * C v) ≤ ∑ v ∈ core, w v := by
        rw [weights]
        calc
          _ ≤ ∑ v ∈ core, peak * C v := sum_le_sum (fun v hv => by
            by_cases h : v = r
            · simp [h, root_zero]
            · rw [core_peak v hv h])
          _ = peak * (∑ v ∈ core, C v) := by rw [Finset.mul_sum]
          _ ≤ _ := by
            rw [Nat.mul_comm (core.card - 1) peak]
            exact Nat.mul_le_mul_left peak (by omega)
      have fringe : (∑ v ∈ coreᶜ, w v * C v) ≤ ∑ v ∈ coreᶜ, w v := by
        apply sum_le_sum
        intro v hv
        by_cases zero : w v = 0
        · simp [zero]
        · have small : C v ≤ 1 := by
            by_contra! big
            exact pair ⟨v, mem_compl.mp hv, by omega, by omega⟩
          simpa using Nat.mul_le_mul_left (w v) small
      rw [← sum_add_sum_compl core (fun v => w v * C v), ← sum_add_sum_compl core w]
      exact Nat.add_le_add central fringe

end Pebbling
