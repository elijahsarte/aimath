import PacketRouting

/-! A stock kept at an intermediate vertex can pay for part of a packet
purchased from an independent source. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem discounted_walk_packet {G : SimpleGraph V} {a u m : V}
    (first : G.Walk a u) (last : G.Walk u m) (stock : ℕ) :
    Produces G (pile a (2 ^ first.length * (2 ^ last.length - stock)) + pile u stock) (pile m 1) := by
  let need := 2 ^ last.length - stock
  have firstLeg := (packets_along_walk first need).add
    (Produces.of_le (G := G) (le_refl (pile u stock)))
  apply firstLeg.trans
  have enough : pile u (2 ^ last.length) ≤ pile u need + pile u stock := by
    intro v
    by_cases h : v = u <;> simp [pile, h, need]
    omega
  exact (Produces.of_le enough).trans (by simpa using packets_along_walk last 1)

theorem apex_intermediate_solves {G : SimpleGraph V} {a u r : V}
    (first : G.Walk a u) (last : G.Walk u r) (p q : ℕ)
    (budget : 2 ^ first.length * 2 ^ last.length ≤ p + 2 ^ first.length * q) :
    Solvable G (pile a p + pile u q) r := by
  have cost : 2 ^ first.length * (2 ^ last.length - q) ≤ p := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have lift : pile a (2 ^ first.length * (2 ^ last.length - q)) ≤ pile a p := by
    intro v
    by_cases h : v = a <;> simp [pile, h, cost]
  exact ((Produces.of_le lift).add (Produces.of_le (le_refl (pile u q)))).trans
    (discounted_walk_packet first last q)

end Pebbling
