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

private theorem join_piles (x : V) (m n : ℕ) : pile x m + pile x n = pile x (m + n) := by
  ext y
  by_cases h : y = x <;> simp [pile, h]

/-- Ship capped batches from a shared pile, using a separate pair for each pebble. -/
theorem send_budgeted_pairs {I : Type*} {G : SimpleGraph V} {a : V}
    (shipments : Finset I) (target : I → V) (packets : I → ℕ) (stock : ℕ)
    (edges : ∀ i ∈ shipments, G.Adj a (target i))
    (budget : (∑ i ∈ shipments, packets i) ≤ stock / 2) :
    Produces G (pile a stock) (∑ i ∈ shipments, pile (target i) (packets i)) := by
  have supply : (∑ i ∈ shipments, pile a (2 * packets i)) ≤ pile a stock := by
    intro v
    by_cases h : v = a
    · simp only [Finset.sum_apply, pile, h, ite_true, ← Finset.mul_sum]
      omega
    · simp [Finset.sum_apply, pile, h]
  exact (Produces.of_le supply).trans <|
    Produces.sum shipments (fun i => pile a (2 * packets i))
      (fun i => pile (target i) (packets i)) (fun i hi => Produces.pairs (edges i hi) (packets i))

/-- The first edge receives up to its quota. The other edge can use every pair
left after reserving that quota, and both output counts are monotone in the stock. -/
theorem split_capped_pairs {G : SimpleGraph V} {a u v : V} (first : G.Adj a u) (second : G.Adj a v)
    (stock quota : ℕ) :
    Produces G (pile a stock) (pile u (min quota (stock / 2)) + pile v (stock / 2 - quota)) := by
  have safe : 2 * min quota (stock / 2) + 2 * (stock / 2 - quota) ≤ stock := by omega
  have available : pile a (2 * min quota (stock / 2)) + pile a (2 * (stock / 2 - quota)) ≤
      pile a stock := by
    rw [join_piles]
    intro w
    by_cases h : w = a <;> simp [pile, h, safe]
  exact (Produces.of_le available).trans
    ((Produces.pairs first (min quota (stock / 2))).add (Produces.pairs second (stock / 2 - quota)))

theorem combine_priced_offers {G : SimpleGraph V} {a u v : V}
    {first second : Config V} {p q : ℕ} (edge : G.Adj u v)
    (left : Produces G (first + pile a p) (pile u 1))
    (right : Produces G (second + pile a q) (pile u 1)) :
    Produces G (first + second + pile a (p + q)) (pile v 1) := by
  have purchases : (first + pile a p) + (second + pile a q) =
      first + second + pile a (p + q) := by
    rw [← join_piles]
    ac_rfl
  have supply := left.add right
  rw [purchases, join_piles] at supply
  exact supply.trans (Produces.move edge)

theorem combine_three_source_deliveries {G : SimpleGraph V} {a b source u v : V}
    {firstA firstB firstPrice secondA secondB secondPrice : ℕ} (edge : G.Adj u v)
    (first : Produces G (pile a firstA + pile b firstB + pile source firstPrice) (pile u 1))
    (second : Produces G (pile a secondA + pile b secondB + pile source secondPrice) (pile u 1)) :
    Produces G (pile a (firstA + secondA) + pile b (firstB + secondB) +
      pile source (firstPrice + secondPrice)) (pile v 1) := by
  have aux : (pile a firstA + pile b firstB) + (pile a secondA + pile b secondB) =
      pile a (firstA + secondA) + pile b (firstB + secondB) := by
    calc
      _ = (pile a firstA + pile a secondA) + (pile b firstB + pile b secondB) := by ac_rfl
      _ = _ := by rw [join_piles, join_piles]
  have delivery := combine_priced_offers edge first second
  rwa [aux] at delivery

theorem collect_from_disjoint_branches {G : SimpleGraph V} {v : V} {C : Config V}
    (children : Finset V) (inputs : V → Config V) (packets : V → ℕ) (stock : ℕ)
    (edges : ∀ u ∈ children, G.Adj u v)
    (supply : ∀ u ∈ children, Produces G (inputs u) (pile u (2 * packets u)))
    (available : (∑ u ∈ children, inputs u) + pile v stock ≤ C) :
    Produces G C (pile v ((∑ u ∈ children, packets u) + stock)) := by
  have moved := Produces.sum children inputs (fun u => pile v (packets u)) fun u hu =>
    (supply u hu).trans (by
      simpa using packets_along_walk (SimpleGraph.Walk.cons (edges u hu) .nil) (packets u))
  have collected : (∑ u ∈ children, pile v (packets u)) + pile v stock =
      pile v ((∑ u ∈ children, packets u) + stock) := by
    ext x
    by_cases hx : x = v <;> simp [Finset.sum_apply, pile, hx]
  have result := (Produces.of_le available).trans
    (moved.add (Produces.of_le (le_refl (pile v stock))))
  rwa [collected] at result

theorem sum_discounts_by_level {I : Type*} (coupons : Finset I) (rebate : I → ℕ)
    (upper : ℕ) (bounded : ∀ i ∈ coupons, rebate i ≤ upper) :
    (∑ i ∈ coupons, rebate i) =
      ∑ t ∈ Finset.range upper, ∑ i ∈ coupons, if t < rebate i then 1 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have levels : (Finset.range upper).filter (fun t => t < rebate i) = Finset.range (rebate i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (bounded i hi), h⟩⟩
  rw [levels]
  simp

theorem count_largest_discounts (rebate : ℕ → ℕ) (sorted : Antitone rebate)
    (slots coupons level : ℕ) (within : slots ≤ coupons) :
    ((Finset.range slots).filter (fun i => level < rebate i)).card =
      min slots ((Finset.range coupons).filter (fun i => level < rebate i)).card := by
  by_cases outside : ∃ i, slots ≤ i ∧ i < coupons ∧ level < rebate i
  · obtain ⟨i, hi, hi', qualifies⟩ := outside
    have includes : Finset.range slots ⊆
        (Finset.range coupons).filter (fun j => level < rebate j) := by
      intro j hj
      have early := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (early.trans_le within),
        qualifies.trans_le (sorted (early.le.trans hi))⟩
    have allSlots : (Finset.range slots).filter (fun j => level < rebate j) =
        Finset.range slots := by
      ext j
      exact ⟨fun hj => (Finset.mem_filter.mp hj).1,
        fun hj => Finset.mem_filter.mpr ⟨hj, (Finset.mem_filter.mp (includes hj)).2⟩⟩
    have enough := Finset.card_le_card includes
    simp only [Finset.card_range] at enough
    rw [allSlots, Finset.card_range, min_eq_left enough]
  · have same : (Finset.range slots).filter (fun j => level < rebate j) =
        (Finset.range coupons).filter (fun j => level < rebate j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨h.1.trans_le within, h.2⟩,
        fun h => ⟨lt_of_not_ge fun late => outside ⟨j, late, h.1, h.2⟩, h.2⟩⟩
    have cap := Finset.card_le_card (Finset.filter_subset (fun j => level < rebate j)
      (Finset.range slots))
    rw [Finset.card_range, same] at cap
    rw [same, min_eq_right cap]

/-- Purchases drawn from a common stack can proceed together when their
combined price and the branch stocks fit in the starting configuration. -/
theorem paid_branches_produce {I : Type*} {G : SimpleGraph V} (branches : Finset I)
    (source meet : V) (cost packets : I → ℕ) (reserve : I → Config V) (C : Config V)
    (available : pile source (2 * ∑ i ∈ branches, cost i) + (∑ i ∈ branches, reserve i) ≤ C)
    (routes : ∀ i ∈ branches,
      Produces G (pile source (2 * cost i) + reserve i) (pile meet (packets i))) :
    Produces G C (pile meet (∑ i ∈ branches, packets i)) := by
  have route := Produces.sum branches _ _ routes
  have budget : (∑ i ∈ branches, (pile source (2 * cost i) + reserve i)) =
      pile source (2 * ∑ i ∈ branches, cost i) + (∑ i ∈ branches, reserve i) := by
    rw [sum_add_distrib]
    congr 1
    ext v
    by_cases h : v = source <;> simp [pile, h, mul_sum]
  have arrivals : (∑ i ∈ branches, pile meet (packets i)) = pile meet (∑ i ∈ branches, packets i) := by
    ext v
    by_cases h : v = meet <;> simp [pile, h]
  rw [budget, arrivals] at route
  exact (Produces.of_le available).trans route

end Pebbling
