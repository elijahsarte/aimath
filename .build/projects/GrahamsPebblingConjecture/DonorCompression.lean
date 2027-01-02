import Lifting
import ConnectedClique

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem donor_compression_limit {G : SimpleGraph V} {r : V} {p a c : ℕ}
    (double : ∀ D : Config V, p + c ≤ ∑ x, D x → Produces G D (pile r 2))
    (critical : ∀ D : Config V, p < ∑ x, (D x + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ x, D x / 2)
    (C : Config (V × I)) (t : I)
    (expensive : ∀ i, i ≠ t → p < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t)) :
    Fintype.card I ≤ 1 ∨ (Fintype.card I - 1) * a + 2 ≤ c := by
  by_cases all : ∀ i, i = t
  · left
    have eq : (univ : Finset I) = {t} := by ext i; simp [all i]
    simpa using (card_le_card eq.subset)
  right
  push Not at all
  obtain ⟨j,hj⟩ := all
  have cap : (∑ x, compressed C j x) < p + c := by
    by_contra! h
    have route := (double _ h).layer (⊤ : SimpleGraph I) j
    rw [layer_pile] at route
    exact bad (((compress_legal G C j).trans route).trans
      (Produces.move (boxProd_adj_right.mpr ((top_adj j t).mpr hj))))
  have lower (i : I) (hi : i ∈ univ.erase t) : a ≤ layerPairs C i := by
    have ne := (mem_erase.mp hi).1
    exact critical (fun x => C (x,i)) (expensive i ne) (fun h => bad (donor_two C r ne h))
  have bound := sum_le_sum lower
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ t),card_univ] at bound
  have split := sum_erase_add univ (layerPairs C) (mem_univ t)
  have eq : (∑ x, compressed C j x) = (∑ i, layerPairs C i) + layerCost C j := by
    have cell (x : V) (i : I) : sent C j (x,i) =
        C (x,i) / 2 + if i = j then (C (x,i) + 1) / 2 else 0 := by
      by_cases h : i = j <;> simp [sent,h]; omega
    simp only [compressed,cell,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [sum_comm]
    rfl
  have := expensive j hj
  omega

theorem clique_small_of_double {G : SimpleGraph V} {r : V} {p a c : ℕ}
    (double : ∀ D : Config V, p + c ≤ ∑ x, D x → Produces G D (pile r 2))
    (critical : ∀ D : Config V, p < ∑ x, (D x + 1) / 2 →
      ¬ Produces G D (pile r 2) → a ≤ ∑ x, D x / 2)
    (small : ∀ (J : Type u) [Fintype J] [DecidableEq J],
      Fintype.card J ≤ 1 ∨ (Fintype.card J - 1) * a + 2 ≤ c →
      ∀ (s : J) (D : Config (V × J)), Fintype.card J * p ≤ ∑ z, D z →
        Solvable (withClique G J) D (r,s))
    (C : Config (V × I)) (t : I) (size : Fintype.card I * p ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r,t) := by
  classical
  by_contra bad
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)), Fintype.card J = n ∧
      Fintype.card J * p ≤ (∑ z, D z) ∧ ¬ Solvable (withClique G J) D (r,s)
  have existsFailure : ∃ n, fails n :=
    ⟨_, I, inferInstance, inferInstance, t, C, rfl, size, bad⟩
  obtain ⟨J, fintype, decEq, s, D, order, mass, failsD⟩ := Nat.find_spec existsFailure
  have expensive (j : J) (ne : j ≠ s) : p < layerCost D j := by
    by_contra! cheap
    let keep : Finset J := univ.erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have cheapOutside (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      have eq : i = j := by simpa [keep] using hi
      rwa [eq]
    obtain ⟨sizeKeep, lift⟩ := retain_bound G keep ⟨s, hs⟩ r p D mass cheapOutside
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, retained keep ⟨s, hs⟩ D, cardKeep, ?_, ?_⟩
      · simpa only [cardKeep] using sizeKeep
      · exact fun h => failsD (lift h)
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  exact failsD (small J (donor_compression_limit double critical D s expensive failsD) s D mass)

theorem DenseDouble.critical {G : SimpleGraph V} {r : V} {k : ℕ}
    (dense : DenseDouble G r k) (d : ℕ) (D : Config V)
    (expensive : Fintype.card V + d < ∑ x, (D x + 1) / 2)
    (bad : ¬ Produces G D (pile r 2)) : k + d + 1 ≤ ∑ x, D x / 2 := by
  let S := univ.filter (fun x => 0 < D x)
  have cap : S.card ≤ Fintype.card V := card_le_univ _
  have eq : (∑ x, (D x + 1) / 2) + (∑ x, D x / 2) = ∑ x, D x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  have upper : (∑ x, (D x + 1) / 2) ≤ (∑ x, D x / 2) + S.card := by
    unfold S
    rw [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split <;> omega
  by_contra! small
  exact bad (dense D (by omega) (by change _ < S.card + k; omega))

theorem dense_clique_reduction {G : SimpleGraph V} {r : V} {k c d : ℕ}
    (dense : DenseDouble G r k)
    (double : ∀ D : Config V, Fintype.card V + d + c ≤ ∑ x, D x →
      Produces G D (pile r 2))
    (small : ∀ (J : Type u) [Fintype J] [DecidableEq J],
      Fintype.card J ≤ 1 ∨ (Fintype.card J - 1) * (k + d + 1) + 2 ≤ c →
      ∀ (s : J) (D : Config (V × J)), Fintype.card J * (Fintype.card V + d) ≤ ∑ z, D z →
        Solvable (withClique G J) D (r,s))
    (C : Config (V × I)) (t : I)
    (size : Fintype.card I * (Fintype.card V + d) ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r,t) :=
  clique_small_of_double double (dense.critical d) small C t size

end Pebbling
#print axioms Pebbling.dense_clique_reduction
