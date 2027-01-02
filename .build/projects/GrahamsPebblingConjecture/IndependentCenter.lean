import HeavyTriangle
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p a : ℕ} {t : I}

def NeighborhoodBound (H : SimpleGraph I) (t : I) (a : ℕ) :=
  ∀ S : Finset I, (∀ i ∈ S, H.Adj i t) → (∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j) → S.card ≤ a

theorem independent_center
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (double : ∀ D : Config V, p+1 < ceilingMass D → Produces G D (pile r 2))
    (center : ∀ i, i ≠ t → H.Adj i t) (cap : NeighborhoodBound H t a)
    (C : Config (V × I)) (size : Fintype.card I*p+a ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  by_contra bad
  let S := univ.erase t
  let E := S.filter fun i => p < layerCost C i
  have edge (i) (hi : i ∈ S) := center i (mem_erase.mp hi).1
  have independent : E.card ≤ a := by
    apply cap E (fun i hi => edge i (mem_filter.mp hi).1)
    intro i hi j hj
    obtain ⟨si,ci⟩ := mem_filter.mp hi
    obtain ⟨sj,cj⟩ := mem_filter.mp hj
    exact heavy_triangle base double C bad (edge i si) (edge j sj) ci cj
  have costs : (∑ i ∈ S, layerCost C i) ≤ S.card*p+E.card := by
    calc
      _ ≤ ∑ i ∈ S, (p + if p < layerCost C i then 1 else 0) := by
        apply sum_le_sum
        intro i hi
        have upper := gathered_donor_cost_of_unsolved r t i (p+1) C (edge i hi) double bad
        have le : layerCost C i ≤ p+1 := by
          apply le_trans _ upper
          exact sum_le_sum fun x _ => by unfold gatheredWithStock; omega
        split <;> omega
      _ = _ := by simp [E,sum_add_distrib]
  have low := gathered_target_mass_of_unsolved r t p C base bad
  have all : closed H t = univ := by
    ext i
    simp only [mem_closed,mem_univ,iff_true]
    exact or_iff_not_imp_left.mpr (center i)
  have point (x : V) : gatheredWithStock H C t x = C (x,t) + ∑ i ∈ S,C (x,i)/2 := by
    unfold gatheredWithStock gathered
    rw [all,← sum_erase_add _ _ (mem_univ t)]
    simp only [ite_true,Nat.zero_div,add_zero]
    exact congrArg _ (sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1])
  simp_rw [point] at low
  rw [sum_add_distrib,sum_comm (s := univ) (t := S)] at low
  rw [Fintype.sum_prod_type,sum_comm,← sum_erase_add _ _ (mem_univ t)] at size
  have split : (∑ i ∈ S,∑ x,C (x,i)) =
      (∑ i ∈ S,layerCost C i) + ∑ i ∈ S,∑ x,C (x,i)/2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (RootTree.mass_decompose (fiberAt C i)).trans (add_comm _ _)
  have card : S.card+1 = Fintype.card I := by simpa only [S,card_univ] using card_erase_add_one (mem_univ t)
  rw [← card,add_mul,one_mul,split] at size
  omega

theorem long_center (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (center : ∀ i, i ≠ t → H.Adj i t) (cap : NeighborhoodBound H t a)
    (C : Config (V × I)) (size : Fintype.card I*p+a ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  have order := order_le_rooted_sufficient r base
  exact independent_center base (long_slack ways (by omega)
    (fun D h => base D (by omega))) center cap C size

end Pebbling
#print axioms Pebbling.independent_center
#print axioms Pebbling.long_center
