import Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Independent pebble supplies can meet at a vertex, even if their walks share
vertices or edges. All packet rules below expand to ordinary legal moves. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem packets_along_walk {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (k : ℕ) :
    Produces G (pile x (2 ^ p.length * k)) (pile y k) := by
  induction p with
  | @nil a =>
    simpa using (Produces.of_le (G := G) (le_refl (pile a k)))
  | @cons a b c edge p ih =>
    have count : 2 ^ (Walk.cons edge p).length * k = 2 * (2 ^ p.length * k) := by
      rw [Walk.length_cons, Nat.pow_succ, mul_assoc, mul_left_comm (2 ^ p.length) 2]
    rw [count]
    exact (Produces.pairs edge _).trans ih

/-- Three packets can enter the occupied subgraph from a single omitted
vertex using six pebbles. Its other piles are reserved independently. -/
theorem feed_three_across_edge {G : SimpleGraph V} {C : Config V} {x y : V}
    (edge : G.Adj x y) (available : 6 ≤ C x) :
    Produces G C (Function.update C x (C x - 6) + pile y 3) := by
  let rest := Function.update C x (C x - 6)
  have joined : rest + pile x 6 = C := by
    ext v
    by_cases hv : v = x
    · subst v
      simp [rest, pile]
      omega
    · simp [rest, pile, hv]
  have transfer : Produces G (rest + pile x 6) (rest + pile y 3) :=
    (Produces.of_le (G := G) (le_refl rest)).add (Produces.pairs edge 3)
  rwa [joined] at transfer

variable [Fintype V]

def walkPackets {G : SimpleGraph V} (C : Config V) (dest : V → V)
    (route : ∀ v, G.Walk v (dest v)) : Config V :=
  ∑ v, pile (dest v) (C v / 2 ^ (route v).length)

/-- Independently shipped stocks can share parts of their routes. -/
theorem independent_walks_produce {G : SimpleGraph V} (C : Config V) (dest : V → V)
    (route : ∀ v, G.Walk v (dest v)) : Produces G C (walkPackets C dest route) := by
  let sent (v : V) := C v / 2 ^ (route v).length
  have send (v : V) : Produces G (pile v (C v)) (pile (dest v) (sent v)) := by
    apply Produces.trans _ (packets_along_walk (route v) (sent v))
    apply Produces.of_le
    intro w
    by_cases h : w = v
    · subst w
      simpa [pile, sent, Nat.mul_comm] using Nat.div_mul_le_self (C v) (2 ^ (route v).length)
    · simp [pile, h]
  have source : (∑ v, pile v (C v)) = C := by
    ext w
    simp [Finset.sum_apply, pile]
  simpa only [source, walkPackets] using Produces.sum univ _ _ (fun v _ => send v)

/-- Each source purchases independent packets along its walk to the meeting
vertex. The resulting supply can purchase the final walk to the target. -/
theorem meeting_walks_solve {G : SimpleGraph V} {m r : V} (C : Config V)
    (route : ∀ v, G.Walk v m) (finish : G.Walk m r)
    (enough : 2 ^ finish.length ≤ ∑ v, C v / 2 ^ (route v).length) :
    Solvable G C r := by
  let sent (v : V) := C v / 2 ^ (route v).length
  have send (v : V) : Produces G (pile v (C v)) (pile m (sent v)) := by
    apply Produces.trans _ (packets_along_walk (route v) (sent v))
    apply Produces.of_le
    intro w
    by_cases h : w = v
    · subst w
      simpa [pile, sent, Nat.mul_comm] using Nat.div_mul_le_self (C v) (2 ^ (route v).length)
    · simp [pile, h]
  have start : (∑ v, pile v (C v)) = C := by
    ext w
    simp [Finset.sum_apply, pile]
  have endPile : (∑ v, pile m (sent v)) = pile m (∑ v, sent v) := by
    ext w
    by_cases h : w = m <;> simp [Finset.sum_apply, pile, h]
  have pooling := Produces.sum univ _ _ (fun v _ => send v)
  rw [start, endPile] at pooling
  apply pooling.trans
  have last := packets_along_walk finish 1
  simp only [Nat.mul_one] at last
  apply Produces.trans _ last
  apply Produces.of_le
  intro w
  by_cases h : w = m
  · simpa only [pile, h, ite_true] using enough
  · simp [pile, h]

omit [Fintype V] in
/-- Three pebbles in excess of the singleton stock support either two
distinct pairs or a stack that can start both routes. -/
theorem excess_supplies_pairs (s : Finset V) (C : Config V)
    (excess : 3 ≤ ∑ v ∈ s, (C v - 1)) :
    ∃ x ∈ s, ∃ y ∈ s, 2 ≤ C x ∧ 2 ≤ C y ∧ (x = y → 4 ≤ C x) := by
  classical
  by_cases stack : ∃ v ∈ s, 4 ≤ C v
  · obtain ⟨x, hx, huge⟩ := stack
    exact ⟨x, hx, x, hx, by omega, by omega, fun _ => huge⟩
  have pair : ∃ v ∈ s, 2 ≤ C v := by
    by_contra! none
    have empty : (∑ v ∈ s, (C v - 1)) = 0 :=
      sum_eq_zero (f := fun v => C v - 1) (fun v hv => by have := none v hv; omega)
    omega
  obtain ⟨x, hx, two⟩ := pair
  by_cases next : ∃ y ∈ s, y ≠ x ∧ 2 ≤ C y
  · obtain ⟨y, hy, ne, enough⟩ := next
    exact ⟨x, hx, y, hy, two, enough, fun eq => (ne eq.symm).elim⟩
  have small : C x < 4 := by
    by_contra! big
    exact stack ⟨x, hx, big⟩
  have empty : (∑ v ∈ s.erase x, (C v - 1)) = 0 := by
    apply sum_eq_zero (f := fun v => C v - 1)
    intro v hv
    obtain ⟨ne, mem⟩ := mem_erase.mp hv
    by_contra! positive
    exact next ⟨v, mem, ne, by omega⟩
  have total := sum_erase_add s (fun v => C v - 1) hx
  rw [empty] at total
  omega

end Pebbling
