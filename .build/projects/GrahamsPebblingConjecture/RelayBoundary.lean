import FullRelay
import TwoLongOne
namespace Pebbling
open Finset SimpleGraph Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {K L : Config V}

theorem root_flow [DecidableRel G.Adj] (flow : Sends (capacity G K L {r}) src dst 2) :
    Produces G (L+(K+K)) (pile r 2) := by
  obtain ⟨D,E,F,g,t⟩ := tally flow
  have eq : F = pile r 2 := by
    have sum : (∑ z ∈ ({r} : Finset V),F z) = 2 := by
      rw [← t.total]
      exact sum_subset (subset_univ _) fun z _ hz => t.dest z hz
    rw [sum_singleton] at sum
    ext z
    by_cases e : z = r
    · simp [pile,e,sum]
    simpa [pile,e] using t.dest z (by simp [e])
  have move := t.route
  rw [eq] at move
  refine (Produces.of_le ?_).trans move
  intro z
  have le : D z ≤ K z := t.stock z
  simp only [Pi.add_apply]
  omega

def RootBoundary (G : SimpleGraph V) (r : V) (R B : Finset V) :=
  (∀ u ∈ R, ∀ v, G.Adj u v → v ≠ r ∧ (v ∈ R ∨ v ∈ B)) ∧
  r ∉ R ∧ r ∉ B ∧ Disjoint R B

theorem relay_boundary {C : Config V} (empty : C r = 0)
    (big : Fintype.card V < ceilingMass C) (fail : ¬ Produces G C (pile r 2)) :
    ∃ R B : Finset V, RootBoundary G r R B ∧ B.card < pairMass C ∧
      (∑ i ∈ Rᶜ,C i/2) ≤ 1 := by
  classical
  let L (i) := C i%2
  let U (i) := C i/2
  have no : ¬ Sends (capacity G U L {r}) src dst 2 := by
    intro flow
    apply fail
    refine (Produces.of_le ?_).trans (root_flow flow)
    intro z
    simp only [Pi.add_apply,L,U]
    omega
  obtain ⟨S,X,cost,small,sep⟩ := thin no
  let R := S.erase r
  let Z := univ.filter (fun i => L i = 0)
  let B := (Z.erase r ∪ X) \ insert r R
  have rr : r ∉ R := notMem_erase _ _
  refine ⟨R,B,⟨?_,rr,by simp [B],?_⟩,?_,?_⟩
  · intro u hu v e
    obtain ⟨nr,alt⟩ := sep u (mem_erase.mp hu).2 v e
    have ne := mt mem_singleton.mpr nr
    refine ⟨ne,?_⟩
    by_cases h : v ∈ R
    · exact Or.inl h
    refine Or.inr (mem_sdiff.mpr ⟨?_,by simp [ne,h]⟩)
    rcases alt with hs|zero|hx
    · exact (h (mem_erase.mpr ⟨ne,hs⟩)).elim
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,zero⟩⟩)
    exact mem_union_right _ hx
  · exact Finset.disjoint_left.mpr fun z hz hb => (mem_sdiff.mp hb).2 (mem_insert_of_mem hz)
  · have point (i : V) : (C i+1)/2 + (if i ∈ Z then 1 else 0) = C i/2+1 := by
      simp [Z,L]
      split <;> omega
    have eq := sum_congr (s₁ := univ) rfl fun i _ => point i
    simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
      smul_eq_mul,Nat.mul_one,Nat.cast_id] at eq
    have card := card_erase_add_one (show r ∈ Z by simp [Z,L,empty])
    have le : B.card ≤ (Z.erase r).card + X.card :=
      (card_le_card sdiff_subset).trans (card_union_le _ _)
    unfold ceilingMass at big
    unfold pairMass
    omega
  have sub : Rᶜ ⊆ insert r Sᶜ := by
    intro z
    simp [R]
  apply le_trans (sum_le_sum_of_subset sub)
  by_cases h : r ∈ Sᶜ
  · rwa [insert_eq_of_mem h]
  rw [sum_insert h,empty,Nat.zero_div,zero_add]
  exact cost
end Pebbling
#print axioms Pebbling.relay_boundary
