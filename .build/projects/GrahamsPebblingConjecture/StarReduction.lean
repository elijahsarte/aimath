import FinalPacking
import PrismCenter
namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d : ℕ}

theorem star_reduction (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (N : Finset V) (cover : ∀ z, G.Adj z r → z ∈ N)
    (center : ∀ i, i ≠ t → H.Adj i t)
    (C : Config (V × I)) (size : Fintype.card I*p+d ≤ ∑ z,C z)
    (bad : ¬ Solvable (G □ H) C (r,t)) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (s : J) (D : Config (V × J))
      (K : SimpleGraph J), (∀ j, j ≠ s → K.Adj j s) ∧
      (∀ i j, i ≠ s → j ≠ s → ¬ K.Adj i j) ∧
      d+1 < Fintype.card J ∧ (Fintype.card J-1)*2 ≤ N.card ∧
      (∀ i, i ≠ s → layerCost D i = p+1) ∧
      Fintype.card J*p+d ≤ (∑ z,D z) ∧ ¬ Solvable (G □ K) D (r,s) := by
  classical
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)) (K : SimpleGraph J), (∀ j, j ≠ s → K.Adj j s) ∧ Fintype.card J = n ∧
      Fintype.card J * p + d ≤ (∑ z, D z) ∧ ¬ Solvable (G □ K) D (r,s)
  have existsFailure : ∃ n, fails n :=
    ⟨_, I, inferInstance, inferInstance, t, C, H, center, rfl, size, bad⟩
  obtain ⟨J, fintype, decEq, s, D, K, cen, order, mass, failsD⟩ := Nat.find_spec existsFailure
  have expensive (j : J) (ne : j ≠ s) : p < layerCost D j := by
    by_contra! cheap
    let keep : Finset J := univ.erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have cheapOutside (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      have eq : i = j := by simpa [keep] using hi
      rwa [eq]
    obtain ⟨_, lift⟩ := retain_bound_on G K keep ⟨s, hs⟩ r p D (by omega) cheapOutside
      (fun i hi => cen i (fun h => hi (h.symm ▸ hs)))
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, retained keep ⟨s, hs⟩ D,
        K.induce (keep : Set J), ?_, cardKeep, ?_, ?_⟩
      · exact fun i h => cen i.val (fun e => h (Subtype.ext e))
      · have rem := retained_mass keep ⟨s,hs⟩ D
        have off : keepᶜ = {j} := by ext; simp [keep]
        rw [off,sum_singleton] at rem
        have ha : keep.card + 1 = Fintype.card J := by
          simpa only [keep,card_univ] using card_erase_add_one (mem_univ j)
        rw [← ha,Nat.add_mul,one_mul] at mass
        rw [cardKeep]
        omega
      · exact fun h => failsD (lift h)
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  have bound := order_le_rooted_sufficient r base
  have double := long_slack ways (by omega : Fintype.card V < p+1)
    (fun D m => base D (by omega))
  have exactCost (i : J) (hi : i ≠ s) : layerCost D i = p+1 := by
    have upper := gathered_donor_cost_of_unsolved r s i (p+1) D (cen i hi) double failsD
    have le : layerCost D i ≤ p+1 := by
      apply le_trans _ upper
      exact sum_le_sum fun x _ => by unfold gatheredWithStock; omega
    have := expensive i hi
    omega
  have card : (univ.erase s).card + 1 = Fintype.card J := by
    simpa only [card_univ] using card_erase_add_one (mem_univ s)
  refine ⟨J,fintype,decEq,s,D,K,cen,?_,?_,?_,exactCost,mass,failsD⟩
  · exact fun i j hi hj => heavy_triangle base double D failsD (cen i hi) (cen j hj)
      (expensive i hi) (expensive j hj)
  · by_contra! small
    apply failsD
    apply independent_center base double cen _ D mass
    intro S e _
    have sub : S ⊆ univ.erase s := fun i hi => mem_erase.mpr ⟨(e i hi).ne,mem_univ _⟩
    have := card_le_card sub
    omega
  have packing := final_packing ways base D failsD (univ.erase s)
    (fun i hi => cen i (mem_erase.mp hi).1) (fun i hi => expensive i (mem_erase.mp hi).1) N cover
  omega

end Pebbling
#print axioms Pebbling.star_reduction
