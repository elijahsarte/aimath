import IndependentCenter
import TwoFinals
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {p : ℕ} {t : I}

omit [Fintype V] in
theorem edge_send {C : Config (V × I)} {i : I} {z : V} (e : H.Adj i t)
    (pair : Produces G (fiberAt C i) (pile z 2)) :
    Produces (G □ H) (layer i (fiberAt C i)) (pile (z,t) 1) := by
  have h := pair.layer H i
  rw [layer_pile] at h
  exact h.trans (Produces.move (boxProd_adj_right.mpr e))

theorem final_packing (ways : TwoLong G r)
    (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (C : Config (V × I)) (bad : ¬ Solvable (G □ H) C (r,t))
    (S : Finset I) (edge : ∀ i ∈ S, H.Adj i t) (high : ∀ i ∈ S, p < layerCost C i)
    (N : Finset V) (cover : ∀ z, G.Adj z r → z ∈ N) : S.card*2 ≤ N.card := by
  classical
  let A (i : I) := N.filter fun z => G.Adj z r ∧ Produces G (fiberAt C i) (pile z 2)
  have large (i) (hi : i ∈ S) : 2 ≤ (A i).card := by
    have no : ¬ Produces G (fiberAt C i) (pile r 2) := by
      intro pair
      apply bad
      refine (Produces.of_le ?_).trans (edge_send (edge i hi) pair)
      intro ⟨x,k⟩
      by_cases h : k = i <;> simp [layer,fiberAt,h]
    have get := donor_avoid (C := fiberAt C i) ways base (high i hi) no
    obtain ⟨a,_,ar,hit⟩ := get r
    obtain ⟨b,ne,br,win⟩ := get a
    have sub : ({b,a} : Finset V) ⊆ A i :=
      insert_subset (mem_filter.mpr ⟨cover b br,br,win⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨cover a ar,ar,hit⟩))
    simpa [ne] using card_le_card sub
  have dis : (S : Set I).PairwiseDisjoint A := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨_,zr,left⟩ := mem_filter.mp hz
    have right := (mem_filter.mp hw).2.2
    have send := (edge_send (edge i hi) left).add (edge_send (edge j hj) right)
    rw [unit_pair] at send
    exact bad (((Produces.of_le (distinct_supply C ne)).trans send).trans
      (Produces.move (boxProd_adj_left.mpr zr)))
  have sub : S.biUnion A ⊆ N := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hi).1
  have upper := card_le_card sub
  rw [card_biUnion dis] at upper
  simpa using (sum_le_sum large).trans upper

end Pebbling
#print axioms Pebbling.edge_send
#print axioms Pebbling.final_packing
