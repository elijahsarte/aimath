import ApexPackets
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Buy multiple independent packets from a common pile. Intermediate
donors each reserve their own stock and discount one packet. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem pooled_discounted_packets {G : SimpleGraph V} {a m : V} (C : Config V)
    (donors : Finset V) (apart : a ∉ donors)
    (first : ∀ v, G.Walk a v) (second : ∀ v, G.Walk v m)
    (direct : G.Walk a m) (goal : ℕ) (availableSlots : donors.card ≤ goal)
    (available : (∑ v ∈ donors, 2 ^ (first v).length * (2 ^ (second v).length - C v)) +
      2 ^ direct.length * (goal - donors.card) ≤ C a) :
    Produces G C (pile m goal) := by
  classical
  let cost (v : V) := 2 ^ (first v).length * (2 ^ (second v).length - C v)
  let ordinary := 2 ^ direct.length * (goal - donors.card)
  have partiallyFunded := Produces.sum donors
    (fun v => pile a (cost v) + pile v (C v)) (fun _ => pile m 1)
    (fun v _ => discounted_walk_packet (first v) (second v) (C v))
  have ordinaryPackets := packets_along_walk direct (goal - donors.card)
  have funded : (∑ v ∈ donors, (pile a (cost v) + pile v (C v))) + pile a ordinary ≤ C := by
    intro u
    simp only [Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply]
    by_cases hu : u = a
    · subst u
      simpa [pile, apart, cost, ordinary] using available
    · by_cases mem : u ∈ donors <;> simp [pile, hu, mem]
  have arrived : (∑ _v ∈ donors, pile m 1) + pile m (goal - donors.card) = pile m goal := by
    ext v
    by_cases h : v = m
    · simp [pile, h, Nat.add_sub_of_le availableSlots]
    · simp [pile, h]
  simpa only [arrived] using (Produces.of_le funded).trans (partiallyFunded.add ordinaryPackets)

theorem discounted_meeting_solves {G : SimpleGraph V} {a m r : V} (C : Config V)
    (donors : Finset V) (apart : a ∉ donors)
    (first : ∀ v, G.Walk a v) (second : ∀ v, G.Walk v m)
    (direct : G.Walk a m) (finish : G.Walk m r)
    (geodesic : ∀ v ∈ donors, (first v).length + (second v).length = direct.length)
    (slots : donors.card ≤ 2 ^ finish.length)
    (discount : 2 ^ direct.length * 2 ^ finish.length ≤ C a +
      ∑ v ∈ donors, 2 ^ (first v).length * min (C v) (2 ^ (second v).length)) :
    Solvable G C r := by
  let cost (v : V) := 2 ^ (first v).length * (2 ^ (second v).length - C v)
  let saving (v : V) := 2 ^ (first v).length * min (C v) (2 ^ (second v).length)
  have onePacket (v : V) (hv : v ∈ donors) : cost v + saving v = 2 ^ direct.length := by
    dsimp [cost, saving]
    rw [← Nat.mul_add]
    have supply : (2 ^ (second v).length - C v) + min (C v) (2 ^ (second v).length) =
        2 ^ (second v).length := by omega
    rw [supply, ← Nat.pow_add, geodesic v hv]
  have sumPacket : (∑ v ∈ donors, cost v) + ∑ v ∈ donors, saving v =
      2 ^ direct.length * donors.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ donors, 2 ^ direct.length := sum_congr rfl onePacket
      _ = _ := by simp [Nat.mul_comm]
  have full : (∑ v ∈ donors, cost v) + 2 ^ direct.length * (2 ^ finish.length - donors.card) +
      (∑ v ∈ donors, saving v) = 2 ^ direct.length * 2 ^ finish.length := by
    rw [add_right_comm, sumPacket, ← Nat.mul_add, Nat.add_sub_of_le slots]
  have affordable : (∑ v ∈ donors, cost v) +
      2 ^ direct.length * (2 ^ finish.length - donors.card) ≤ C a := by
    change 2 ^ direct.length * 2 ^ finish.length ≤ C a + ∑ v ∈ donors, saving v at discount
    omega
  exact (pooled_discounted_packets C donors apart first second direct _ slots affordable).trans
    (by simpa using packets_along_walk finish 1)

theorem combine_priced_offers {G : SimpleGraph V} {a u v : V}
    {first second : Config V} {p q : ℕ} (edge : G.Adj u v)
    (left : Produces G (first + pile a p) (pile u 1))
    (right : Produces G (second + pile a q) (pile u 1)) :
    Produces G (first + second + pile a (p + q)) (pile v 1) := by
  have combine (x : V) (m n : ℕ) : pile x m + pile x n = pile x (m + n) := by
    ext y
    by_cases h : y = x <;> simp [pile, h]
  have purchases : (first + pile a p) + (second + pile a q) =
      first + second + pile a (p + q) := by
    rw [← combine]
    ac_rfl
  have supply := left.add right
  rw [purchases, combine] at supply
  exact supply.trans (Produces.move edge)

end Pebbling
