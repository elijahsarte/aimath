import PrismDemand
import PrismSeed

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {r : V} {p : ℕ}

theorem clique_minimal {d : ℕ} (C : Config (V × I)) (t : I)
    (size : Fintype.card I * p + d ≤ ∑ z,C z)
    (bad : ¬ Solvable (withClique G I) C (r,t)) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (s : J) (D : Config (V × J)),
      Fintype.card J * p + d ≤ (∑ z,D z) ∧ ¬ Solvable (withClique G J) D (r,s) ∧
      ∀ i, i ≠ s → p < layerCost D i := by
  classical
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)), Fintype.card J = n ∧
      Fintype.card J * p + d ≤ (∑ z, D z) ∧ ¬ Solvable (withClique G J) D (r,s)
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
    obtain ⟨_, lift⟩ := retain_bound G keep ⟨s, hs⟩ r p D (by omega) cheapOutside
    have rem := retained_mass keep ⟨s,hs⟩ D
    have off : keepᶜ = {j} := by ext; simp [keep]
    rw [off,sum_singleton] at rem
    have ha : keep.card + 1 = Fintype.card J := by
      simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
    rw [← ha,Nat.add_mul,one_mul] at mass
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, retained keep ⟨s, hs⟩ D, cardKeep, ?_, ?_⟩
      · rw [cardKeep]; omega
      · exact fun h => failsD (lift h)
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  exact ⟨J,fintype,decEq,s,D,mass,failsD,expensive⟩

theorem clique_defect_one {d : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (double : ∀ D : Config V, p+1 < ceilingMass D → Produces G D (pile r 2))
    (seed : ∀ T D : Config V, ceilingMass D = p+1 →
      2*p+d ≤ (∑ x,T x)+∑ x,D x → Solvable (withClique G Bool) (prismStock T D) (r,false))
    (C : Config (V × I)) (t : I) (size : Fintype.card I*p+d ≤ ∑ z,C z) :
    Solvable (withClique G I) C (r,t) := by
  by_contra bad
  obtain ⟨J,fintype,decEq,s,D,mass,failsD,expensive⟩ := clique_minimal C t size bad
  let S := univ.erase s
  have card : S.card + 1 = Fintype.card J := by
    simpa only [S,card_univ] using card_erase_add_one (mem_univ s)
  have total : Fintype.card J * p + d ≤ (∑ i ∈ S, ∑ x, D (x,i)) + ∑ x, D (x,s) := by
    rw [sum_erase_add univ (fun i => ∑ x, D (x,i)) (mem_univ s)]
    rwa [Fintype.sum_prod_type,sum_comm] at mass
  by_cases non : S.Nonempty
  · obtain ⟨i,hi⟩ := non
    have is := (mem_erase.mp hi).1
    obtain ⟨B,_,cost,no⟩ := donor_bonus base expensive failsD i is
    have bound : layerCost D i + (Fintype.card J - 2) ≤ p+1 := by
      by_contra! above
      exact no (double B (by unfold ceilingMass; omega))
    have high := expensive i is
    have eq : S = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by rw [card_singleton]; omega) |>.symm
    rw [eq,card_singleton] at card
    rw [eq,sum_singleton,← card] at total
    have good := seed (fiberAt D s) (fiberAt D i) (by change layerCost D i = p+1; omega)
      (by unfold fiberAt; omega)
    exact failsD ((Produces.of_le (distinct_supply D is.symm)).trans (prism_lift is good))
  · have eq := not_nonempty_iff_eq_empty.mp non
    rw [eq,card_empty] at card
    rw [eq,sum_empty,zero_add,← card,zero_add,one_mul] at total
    have route := (base (fiberAt D s) (by change p ≤ ∑ x,D (x,s); omega)).layer (⊤ : SimpleGraph J) s
    rw [layer_pile] at route
    apply failsD
    apply Produces.trans _ route
    apply Produces.of_le
    intro ⟨x,l⟩
    by_cases h : l = s <;> simp [layer,fiberAt,h]

end Pebbling
#print axioms Pebbling.clique_minimal
#print axioms Pebbling.clique_defect_one
