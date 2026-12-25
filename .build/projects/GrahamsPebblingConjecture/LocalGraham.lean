import LocalDegree
import SupportedStock
import CodegreePartner

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]
theorem local_graham (f : Row.Frame G r)
    (degree : ∀ i, i ≠ t → ¬ H.Adj i t → d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (ratio : 4*Fintype.card I ≤ p+d+5)
    (C : Config (V × I)) (size : 5*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  by_cases high : 4*Fintype.card I ≤ p+3
  · exact (pentagon_large_partner f base high).1 C size
  have ord := order_le_rooted_sufficient t base
  by_cases center : ∀ i, i ≠ t → H.Adj i t
  · apply centered_product_sufficient G H r t 5 center _ _ C (by omega)
    · intro D h
      exact Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
        D 1 (by omega)
    · intro D h
      change 5 < ceilingMass D at h
      exact Row.odd_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
        D 1 (by omega)
  push Not at center
  obtain ⟨z,ne,miss⟩ := center
  have cap : Capacity H t d (fun _ => 1) := by
    intro i
    refine ⟨le_rfl,?_⟩
    by_cases e : i = t
    · subst i
      right
      apply Produces.of_le
      intro x
      by_cases b : x = t <;> simp [pile,b]
    by_cases a : H.Adj i t
    · exact Or.inr (Produces.move a)
    exact Or.inl (degree i e a)
  have count : d+1 ≤ Fintype.card I := by
    have sub : insert z (univ.filter (H.Adj z)) ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_univ] at le
    have := degree z ne miss
    omega
  by_cases large : 4*Fintype.card I+d+5 < 4*p
  · exact local_degree f cap base (by simpa using large) C (by omega)
  have small : Fintype.card I ≤ 2 := by omega
  have ways : TwoWays H t := by
    intro i ne miss
    obtain ⟨w,edge⟩ := pile_neighbor ne (base (pile i p) (by simp [pile]))
    have all : (univ : Finset I) = {i,t} := by
      symm
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,card_insert_of_notMem (by simp [ne]),card_singleton]
      omega
    have hw := mem_univ w
    rw [all,mem_insert,mem_singleton] at hw
    exact (miss (hw.resolve_left edge.ne.symm ▸ edge)).elim
  apply two_ways_product (p := 5) _ _ ways C (by omega)
  · intro D h
    exact Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
      D 1 (by omega)
  · intro D h
    exact Row.odd_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
      D 1 (by omega)

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.local_graham
