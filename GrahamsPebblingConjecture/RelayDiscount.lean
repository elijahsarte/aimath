import PacketRouting

/-! A reserved odd pebble at a two-edge relay reduces the source cost by two. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem relay_discount_packets {G : SimpleGraph V} {a b z : V}
    (relays : Finset V) (incoming : ∀ u ∈ relays, G.Adj a u)
    (outgoing : ∀ u ∈ relays, G.Adj u b) (az : G.Adj a z) (zb : G.Adj z b) (k : ℕ) :
    Produces G (pile a (2 * relays.card + 4 * k) + ∑ u ∈ relays, pile u 1)
      (pile b (relays.card + k)) := by
  have discounted (u : V) (hu : u ∈ relays) :
      Produces G (pile a 2 + pile u 1) (pile b 1) := by
    apply ((Produces.move (incoming u hu)).add (Produces.of_le (le_refl (pile u 1)))).trans
    convert Produces.move (outgoing u hu) using 1
    ext v
    by_cases h : v = u <;> simp [pile, h]
  have joined := Produces.sum relays _ _ discounted
  have full : Produces G (pile a (4 * k)) (pile b k) := by
    rw [show 4 * k = 2 * (2 * k) by omega]
    exact (Produces.pairs az (2 * k)).trans (Produces.pairs zb k)
  have fromSource : (∑ u ∈ relays, (pile a 2 + pile u 1)) + pile a (4 * k) =
      pile a (2 * relays.card + 4 * k) + ∑ u ∈ relays, pile u 1 := by
    rw [sum_add_distrib]
    ext v
    by_cases h : v = a <;> simp [Finset.sum_apply, pile, h, mul_comm 2, add_right_comm]
  have delivered : (∑ _u ∈ relays, pile b 1) + pile b k = pile b (relays.card + k) := by
    ext v
    by_cases h : v = b <;> simp [pile, h]
  simpa only [fromSource, delivered] using joined.add full

end Pebbling
