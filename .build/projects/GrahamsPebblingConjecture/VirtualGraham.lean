import VirtualDegree

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]
theorem virtual_graham (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : 4*Fintype.card I ≤ p+d+4)
    (C : Config (V × I)) (size : 5*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  by_cases high : 4*Fintype.card I ≤ p+3
  · exact (pentagon_large_partner f base high).1 C size
  have count : d+1 ≤ Fintype.card I := by
    have sub : insert t (univ.filter (H.Adj t)) ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_univ] at le
    have := degree t
    omega
  have ord := order_le_rooted_sufficient t base
  by_cases large : 4*Fintype.card I+d+4 < 4*p
  · exact virtual_degree f degree base large C (by omega)
  have ht := degree t
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (univ.filter (H.Adj t)).card by omega)
  have adj := (mem_filter.mp hu).2
  have all : (univ : Finset I) = {t,u} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_insert_of_notMem (by simp [adj.ne]),card_singleton]
    omega
  have pair : ∀ D : Config I, 2 ≤ ∑ i, D i → Solvable H D t := by
    intro D h
    rw [all,sum_insert (by simp [adj.ne]),sum_singleton] at h
    by_cases yes : 0 < D t
    · apply Produces.of_le
      intro z
      by_cases e : z = t <;> simp [pile,e]; omega
    refine (Produces.of_le ?_).trans (Produces.move adj.symm)
    intro z
    by_cases e : z = u <;> simp [pile,e]; omega
  exact linear_partner_demand C 4 4 2 1 (by decide)
    (fun k D h => Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt
      f.cover D (k+1) (by omega)) pair (by omega)

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.virtual_graham
