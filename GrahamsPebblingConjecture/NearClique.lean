import Minimal

/-! If every vertex has few nonneighbors, a smallest failed product can
retain only a bounded number of expensive columns adjacent to the target. -/

namespace Pebbling

open Finset SimpleGraph

universe u v

variable {V : Type v} {I : Type u}
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def BoundedMissing (H : SimpleGraph I) (d : ℕ) : Prop :=
  ∀ t, (closed H t)ᶜ.card ≤ d

theorem BoundedMissing.induce {H : SimpleGraph I} {d : ℕ} (h : BoundedMissing H d)
    (s : Finset I) : BoundedMissing (H.induce (s : Set I)) d := by
  classical
  intro t
  let embedding : s ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have cover : ((closed (H.induce (s : Set I)) t)ᶜ).map embedding ⊆ (closed H t.val)ᶜ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    apply mem_compl.mpr
    intro edge
    apply mem_compl.mp hj
    apply (mem_closed ..).mpr
    rcases (mem_closed ..).mp edge with eq | adj
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr adj
  exact ((Finset.card_map embedding).symm.le.trans (card_le_card cover)).trans (h t.val)

/-- For a rooted factor with one-pebble bound p, suppose every costly donor
that cannot deliver two pebbles supplies at least a pairs. If at most d edges
are missing at any vertex of the other factor and p ≤ (m-d)*a, then the
product bound for all such factors of order m extends to every order ≥ m. -/
theorem bounded_missing_from_base_order {G : SimpleGraph V} {H : SimpleGraph I}
    (r : V) (p a d m : ℕ)
    (base : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (critical : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ v, D v / 2)
    (threshold : p ≤ (m - d) * a)
    (small : ∀ (J : Type u) [Fintype J] [DecidableEq J] (K : SimpleGraph J),
      BoundedMissing K d → Fintype.card J = m →
      ∀ (C : Config (V × J)) (t : J), m * p ≤ ∑ z, C z → Solvable (G □ K) C (r, t))
    (missing : BoundedMissing H d) (order : m ≤ Fintype.card I)
    (C : Config (V × I)) (t : I) (size : Fintype.card I * p ≤ ∑ z, C z) :
    Solvable (G □ H) C (r, t) := by
  classical
  by_contra failure
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (K : SimpleGraph J) (s : J) (D : Config (V × J)), Fintype.card J = n ∧
      m ≤ n ∧ BoundedMissing K d ∧ n * p ≤ ∑ z, D z ∧ ¬ Solvable (G □ K) D (r, s)
  have witness : ∃ n, fails n :=
    ⟨Fintype.card I, I, inferInstance, inferInstance, H, t, C, rfl, order, missing, size, failure⟩
  obtain ⟨J, _, _, K, s, D, card, enough, gap, capacity, bad⟩ := Nat.find_spec witness
  have bigger : m < Nat.find witness := by
    by_contra! h
    have same : Nat.find witness = m := le_antisymm h enough
    exact bad (small J K gap (card.trans same) D s (by rwa [← same]))
  have expensive (j : J) (adj : K.Adj j s) : p < layerCost D j := by
    by_contra! cheap
    let keep := (univ : Finset J).erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨adj.ne.symm, mem_univ _⟩
    have outside (i : J) (hi : i ∉ keep) : i = j := by simpa [keep] using hi
    have cost (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      rwa [outside i (mem_compl.mp hi)]
    have reach (i : J) (hi : i ∉ keep) : K.Adj i s := by
      rwa [outside i hi]
    have hsize : Fintype.card J * p ≤ ∑ z, D z := by rwa [card]
    obtain ⟨border, lift⟩ := retain_bound_on G K keep ⟨s, hs⟩ r p D hsize cost reach
    have count : keep.card + 1 = Fintype.card J := by
      simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
    have reduced : fails keep.card :=
      ⟨keep, inferInstance, inferInstance, K.induce (keep : Set J), ⟨s, hs⟩,
        retained keep ⟨s, hs⟩ D, Fintype.card_coe _, by omega, gap.induce keep, border,
        fun h => bad (lift h)⟩
    have min := Nat.find_min' witness reduced
    omega
  let donors := (closed K s).erase s
  have per (i : J) (hi : i ∈ donors) : a ≤ layerPairs D i := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hi
    have adj := ((mem_closed ..).mp mem).resolve_left ne
    exact critical _ (expensive i adj) (fun h => bad (donor_two_on D r adj h))
  have charge : donors.card * a ≤ ∑ i ∈ donors, layerPairs D i := by
    simpa using sum_le_sum per
  have pool : (∑ i ∈ donors, layerPairs D i) ≤ ∑ v, gathered K D s v := by
    unfold gathered layerPairs
    rw [sum_comm]
    apply sum_le_sum
    intro v _
    have incl : donors ⊆ closed K s := fun _ hi => (mem_erase.mp hi).2
    exact sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
  have bounded : (∑ v, gathered K D s v) < p := by
    by_contra! enoughMass
    have cause := (base _ enoughMass).layer K s
    rw [layer_pile] at cause
    exact bad ((gather_legal G K D s).trans cause)
  have ht : s ∈ closed K s := (mem_closed ..).mpr (Or.inl rfl)
  have cards : donors.card + 1 = (closed K s).card := card_erase_add_one ht
  have compl := card_compl_add_card (closed K s)
  have missingCount := gap s
  have enoughDonors : m - d ≤ donors.card := by omega
  have high := threshold.trans (Nat.mul_le_mul_right a enoughDonors)
  exact (not_le_of_gt (charge.trans_lt (pool.trans_lt bounded))) high

end Pebbling
