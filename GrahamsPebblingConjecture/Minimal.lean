import Lifting
import Dense

/-! An exact-size, minimum-order clique counterexample charges each donor
for its pairs and for the extra pebble lost when discarding its layer. -/

namespace Pebbling

open Finset SimpleGraph

universe u v

variable {V : Type v} {I : Type u}
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [DecidableEq V] in
private theorem clique_accounting (C : Config (V × I)) (t : I) :
    (∑ v, compressed C t v) + ∑ i ∈ univ.erase t, layerCost C i = ∑ z, C z := by
  classical
  have pay (i : I) : (∑ v, sent C t (v, i)) +
      (if i ≠ t then layerCost C i else 0) = ∑ v, C (v, i) := by
    by_cases hi : i = t
    · subst i
      simp [sent]
    · simp only [sent, hi, ite_false, ne_eq, not_false_eq_true, ite_true, layerCost,
        ← sum_add_distrib]
      exact sum_congr rfl (fun v _ => by omega)
  have total := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => pay i)
  rw [sum_add_distrib, ← sum_filter] at total
  have layers : univ.filter (fun i : I => i ≠ t) = univ.erase t := by ext i; simp
  rw [layers] at total
  simpa only [compressed, Fintype.sum_prod_type, sum_comm (f := fun v i => sent C t (v, i)),
    sum_comm (f := fun v i => C (v, i))] using total

/-- In an exact-size configuration whose other layers each cost more than p,
their costs include one extra pebble per layer beyond p. -/
theorem exact_donor_bound {G : SimpleGraph V} (r : V) (p a : ℕ)
    (critical : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ v, D v / 2)
    (C : Config (V × I)) (t : I) (size : (∑ z, C z) = Fintype.card I * p)
    (expensive : ∀ i ≠ t, p < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r, t)) :
    (Fintype.card I - 1) * (a + 1) ≤ p := by
  classical
  let donors : Finset I := univ.erase t
  have cards : donors.card + 1 = Fintype.card I := by
    simpa only [donors, card_univ] using card_erase_add_one (mem_univ t)
  have loss : donors.card * (p + 1) ≤ ∑ i ∈ donors, layerCost C i := by
    simpa using (sum_le_sum (s := donors) (f := fun _ => p + 1)
      (fun i hi => Nat.succ_le_of_lt (expensive i (mem_erase.mp hi).1)))
  have pairs : donors.card * a ≤ ∑ i ∈ donors, layerPairs C i := by
    simpa using (sum_le_sum (s := donors) (f := fun _ => a) (fun i hi => by
      have ne := (mem_erase.mp hi).1
      exact critical _ (expensive i ne) (fun h => bad (donor_two C r ne h))))
  have capacity : (∑ i ∈ donors, layerPairs C i) ≤ ∑ v, compressed C t v := by
    unfold layerPairs compressed
    rw [sum_comm]
    apply sum_le_sum
    intro v _
    have eq : (∑ i ∈ donors, C (v, i) / 2) = ∑ i ∈ donors, sent C t (v, i) :=
      sum_congr rfl (fun i hi => by simp [sent, (mem_erase.mp hi).1])
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have account := clique_accounting C t
  change (∑ v, compressed C t v) + (∑ i ∈ donors, layerCost C i) = ∑ z, C z at account
  rw [size, ← cards, Nat.add_mul, Nat.one_mul] at account
  have count : Fintype.card I - 1 = donors.card := by omega
  rw [count, Nat.mul_succ]
  rw [Nat.mul_succ] at loss
  omega

/-- A smallest counterexample on any finite clique has exact size and all its
non-target columns cost more than p to delete after transferring their pairs. -/
theorem minimal_clique_counterexample {G : SimpleGraph V} (r : V) (p a : ℕ)
    (critical : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ v, D v / 2)
    (C : Config (V × I)) (t : I) (size : Fintype.card I * p ≤ ∑ z, C z)
    (bad : ¬ Solvable (withClique G I) C (r, t)) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (s : J) (D : Config (V × J)),
      (Fintype.card J - 1) * (a + 1) ≤ p ∧
      (∑ z, D z) = Fintype.card J * p ∧ ¬ Solvable (withClique G J) D (r, s) := by
  classical
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)), Fintype.card J = n ∧
      (∑ z, D z) = Fintype.card J * p ∧ ¬ Solvable (withClique G J) D (r, s)
  obtain ⟨C', le, mass⟩ := subconfig_of_size C _ size
  have existsFailure : ∃ n, fails n :=
    ⟨Fintype.card I, I, inferInstance, inferInstance, t, C', rfl, mass,
      fun h => bad ((Produces.of_le le).trans h)⟩
  obtain ⟨J, fintype, decEq, s, D, order, mass, failsD⟩ := Nat.find_spec existsFailure
  have expensive (j : J) (ne : j ≠ s) : p < layerCost D j := by
    by_contra! cheap
    let keep : Finset J := univ.erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have cheapOutside (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      have eq : i = j := by simpa [keep] using hi
      rwa [eq]
    obtain ⟨sizeKeep, lift⟩ := retain_bound G keep ⟨s, hs⟩ r p D mass.ge cheapOutside
    obtain ⟨E, leE, massE⟩ := subconfig_of_size _ _ sizeKeep
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, E, cardKeep, ?_, ?_⟩
      · simpa only [cardKeep] using massE
      · exact fun h => failsD (lift ((Produces.of_le leE).trans h))
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  exact ⟨J, fintype, decEq, s, D, exact_donor_bound r p a critical D s mass expensive failsD,
    mass, failsD⟩

/-- When two expensive donors would exceed the exact budget, it suffices to
establish the rooted product bound for clique orders one and two. -/
theorem clique_from_two_layers {G : SimpleGraph V} (r : V) (p a : ℕ)
    (critical : ∀ D : Config V, p < ∑ v, (D v + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ v, D v / 2)
    (strict : p < 2 * (a + 1))
    (small : ∀ (J : Type u) [Fintype J] [DecidableEq J], Fintype.card J ≤ 2 →
      ∀ (s : J) (D : Config (V × J)), (∑ z, D z) = Fintype.card J * p →
        Solvable (withClique G J) D (r, s))
    (C : Config (V × I)) (t : I) (size : Fintype.card I * p ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r, t) := by
  by_contra failure
  obtain ⟨J, _, _, s, D, bound, mass, bad⟩ :=
    minimal_clique_counterexample r p a critical C t size failure
  have atMostTwo : Fintype.card J ≤ 2 := by
    by_contra! many
    have h := Nat.mul_le_mul_right (a + 1) (show 2 ≤ Fintype.card J - 1 by omega)
    omega
  exact bad (small J atMostTwo s D mass)

end Pebbling
