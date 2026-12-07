import Reduction

namespace Pebbling

open Finset SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [Fintype I] in
theorem donor_two_on {G : SimpleGraph V} {H : SimpleGraph I}
    (C : Config (V × I)) (r : V) {i t : I}
    (edge : H.Adj i t) (h : Produces G (fun v => C (v, i)) (pile r 2)) :
    Solvable (G □ H) C (r, t) := by
  have supply : layer i (fun v => C (v, i)) ≤ C := by
    intro ⟨v, j⟩
    by_cases hj : j = i <;> simp [layer, hj]
  have moves := h.layer H i
  rw [layer_pile] at moves
  exact ((Produces.of_le supply).trans moves).trans (Produces.move (boxProd_adj_right.mpr edge))

omit [Fintype V] [Fintype I] in
theorem donor_two {G : SimpleGraph V} (C : Config (V × I)) (r : V) {i t : I}
    (hi : i ≠ t) (h : Produces G (fun v => C (v, i)) (pile r 2)) :
    Solvable (withClique G I) C (r, t) :=
  donor_two_on C r ((top_adj i t).mpr hi) h

/-- A failed product placement yields a failed smaller clique with the same
budget per layer. Each retained non-target column uses at least a pairs. The
bound a is a property of two-pebble failures on the factor alone. -/
theorem small_counterexample {G : SimpleGraph V} (r : V) (p a : ℕ)
    (base : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (critical : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ v, D v / 2)
    (C : Config (V × I)) (t : I) (size : Fintype.card I * p ≤ ∑ z, C z)
    (bad : ¬ Solvable (withClique G I) C (r, t)) :
    ∃ (s : Finset I) (ht : t ∈ s), (s.card - 1) * a < p ∧
      s.card * p ≤ ∑ z, retained s ⟨t, ht⟩ C z ∧
      ¬ Solvable (withClique G s) (retained s ⟨t, ht⟩ C) (r, ⟨t, ht⟩) := by
  classical
  let donors := (univ.erase t).filter (fun i => p < layerCost C i)
  let s := insert t donors
  have absent : t ∉ donors := by simp [donors]
  have ht : t ∈ s := mem_insert_self ..
  have cheap (i : I) (hi : i ∈ sᶜ) : layerCost C i ≤ p := by
    by_contra! large
    have outside := mem_compl.mp hi
    have ne : i ≠ t := by rintro rfl; exact outside ht
    exact outside (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_univ _⟩, large⟩))
  obtain ⟨budget, lift⟩ := retain_bound G s ⟨t, ht⟩ r p C size cheap
  refine ⟨s, ht, ?_, budget, fun h => bad (lift h)⟩
  have per (i : I) (hi : i ∈ donors) : a ≤ layerPairs C i := by
    obtain ⟨mem, expensive⟩ := mem_filter.mp hi
    exact critical _ expensive (fun h => bad (donor_two C r (mem_erase.mp mem).1 h))
  have count : donors.card * a ≤ ∑ i ∈ donors, layerPairs C i := by
    simpa using sum_le_sum per
  have allPairs : (∑ i ∈ donors, layerPairs C i) ≤ ∑ i, layerPairs C i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have cover : (∑ i, layerPairs C i) ≤ ∑ v, compressed C t v := by
    unfold layerPairs compressed
    rw [sum_comm]
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro i _
    by_cases hi : i = t <;> simp [sent, hi]
    omega
  have small : (∑ v, compressed C t v) < p := by
    by_contra! enough
    have moved := (base _ enough).layer (⊤ : SimpleGraph I) t
    rw [layer_pile] at moved
    exact bad ((compress_legal G C t).trans moved)
  simpa [s, card_insert_of_notMem absent] using
    lt_of_le_of_lt (count.trans (allPairs.trans cover)) small

end Pebbling
