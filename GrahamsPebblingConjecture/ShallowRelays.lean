import LargeSupportRouting

/-! A depth-two forest charges no residue to initially occupied sites.
Only emptied relays can withhold one pebble after sending their pairs. -/

namespace Pebbling

open Finset SimpleGraph

variable {V I : Type*} [DecidableEq V] [Fintype V]

theorem shallow_relay_budget (parent : V → V) (core holes : Finset V)
    (weight excess sent after : V → ℕ)
    (positive : ∀ v, 1 ≤ weight v)
    (coreWeight : ∀ v ∈ core, weight v ≤ 4)
    (holeWeight : ∀ v ∈ holes, weight v ≤ 2)
    (paid : ∀ u, 2 * weight u * sent u ≤ weight (parent u) * sent u)
    (localStock : ∀ v, excess v + ∑ u, (if parent u = v then sent u else 0) ≤
      2 * sent v + (if v ∈ core then after v else 0) + (if v ∈ holes then 1 else 0)) :
    ∑ v, excess v ≤ 4 * (∑ v ∈ core, after v) + 2 * holes.card := by
  let coreBudget (v : V) := if v ∈ core then after v else 0
  let holesBudget (v : V) := if v ∈ holes then (1 : ℕ) else 0
  have local' (v : V) : excess v + ∑ u, (if parent u = v then sent u else 0) ≤
      2 * sent v + (coreBudget v + holesBudget v) := by
    simpa only [coreBudget, holesBudget, ← Nat.add_assoc] using localStock v
  have bound := weighted_pebble_balance parent weight excess sent (coreBudget + holesBudget) positive
    paid local'
  simp only [Pi.add_apply, Nat.mul_add, sum_add_distrib] at bound
  apply bound.trans
  apply Nat.add_le_add
  · calc
      (∑ v, weight v * coreBudget v) = ∑ v ∈ core, weight v * after v := by
        simp only [coreBudget, mul_ite, mul_zero]
        rw [← sum_filter]
        simp
      _ ≤ ∑ v ∈ core, 4 * after v := sum_le_sum
        (fun v hv => Nat.mul_le_mul_right (after v) (coreWeight v hv))
      _ = _ := by rw [Finset.mul_sum]
  · calc
      (∑ v, weight v * holesBudget v) = ∑ v ∈ holes, weight v := by
        simp only [holesBudget, mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        simp
      _ ≤ ∑ _v ∈ holes, 2 := sum_le_sum holeWeight
      _ = _ := by simp [Nat.mul_comm]

theorem capacity_pays_for_occupied_routes (stock passages sources : ℕ)
    (startsUse : sources ≤ passages) (occupied : 0 < passages → 1 ≤ stock)
    (startsHavePairs : sources ≤ stock / 2)
    (capacity : passages ≤ max 1 (stock / 2)) : passages + sources ≤ stock := by
  by_cases small : stock < 2
  · have half : stock / 2 = 0 := by omega
    have one : passages ≤ 1 := by simpa [half] using capacity
    by_cases used : 0 < passages
    · have positive := occupied used
      omega
    · omega
  · have positive : 1 ≤ stock / 2 := by omega
    rw [max_eq_right positive] at capacity
    omega

omit [Fintype V] in
theorem occupied_routes_deliver_four {G : SimpleGraph V} {C : Config V} {a : V}
    (routes : Finset I) (held : ℕ) (count : routes.card + held = 4)
    (origin : I → V) (walk : ∀ i, G.Walk (origin i) a)
    (funded : (∑ i ∈ routes,
      ((fun v => (walk i).support.dropLast.count v) + pile (origin i) 1)) + pile a held ≤ C) :
    Produces G C (pile a 4) := by
  have moved := Produces.sum routes _ _ (fun i _ => walk_to_empty (walk i))
  have packetCount : (∑ _i ∈ routes, pile a 1) + pile a held = pile a 4 := by
    ext v
    by_cases h : v = a <;> simp [pile, h, count]
  have transfer := (Produces.of_le funded).trans
    (moved.add (Produces.of_le (G := G) (le_refl (pile a held))))
  rwa [packetCount] at transfer

omit [Fintype V] in
theorem four_packets_cross_two_relays {G : SimpleGraph V} {C : Config V} {a b r : V}
    (gather : Produces G C (pile a 4)) (first : G.Adj a b) (second : G.Adj b r) :
    Solvable G C r :=
  (gather.trans (Produces.pairs first 2)).trans (Produces.move second)

end Pebbling
