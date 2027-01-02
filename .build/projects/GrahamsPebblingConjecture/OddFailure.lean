import PoolPay
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)} {X : Finset I}

structure OddFailure (G : SimpleGraph V) (r : V) (p : ℕ) (H : SimpleGraph I) (t : I)
    (C : Config (V × I)) (X : Finset I) : Prop where
  base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r
  two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2)
  ways : TwoWays H t
  rich : (X.card+1)*p < layerCost C t + ∑ i ∈ X,layerCost C i
  bad : ¬ Produces (G □ H) C (pile (r,t) 2)
  out : t ∉ X
  near : ∀ u, H.Adj u t → u ∈ X
  heavy : ∀ i ∈ X, ¬ H.Adj i t → p < layerCost C i

theorem odd_reduce (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ways : TwoWays H t) (high : Fintype.card I*p < ceilingMass C)
    (bad : ¬ Produces (G □ H) C (pile (r,t) 2)) :
    ∃ X, OddFailure G r p H t C X := by
  classical
  let S := univ.erase t
  let X := S.filter fun i => H.Adj i t ∨ p < layerCost C i
  have sub : X ⊆ S := filter_subset _ _
  refine ⟨X,base,two,ways,?_,bad,fun h => (mem_erase.mp (sub h)).1 rfl,
    fun u e => mem_filter.mpr ⟨mem_erase.mpr ⟨e.ne,mem_univ _⟩,Or.inl e⟩,
    fun _ hi no => (mem_filter.mp hi).2.resolve_left no⟩
  have low : (∑ i ∈ S \ X,layerCost C i) ≤ (S \ X).card*p := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => b (mem_filter.mpr ⟨a,Or.inr h⟩)
  have card : S.card + 1 = Fintype.card I := by
    simpa only [S,card_univ] using card_erase_add_one (mem_univ t)
  have eq : ceilingMass C = (∑ i ∈ S,layerCost C i) + layerCost C t := by
    rw [sum_erase_add univ (layerCost C) (mem_univ t)]
    unfold ceilingMass
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [eq,← sum_sdiff sub,← card,← card_sdiff_add_card_eq_card sub,add_assoc,add_mul] at high
  omega

namespace OddFailure
omit [Fintype I]
variable (h : OddFailure G r p H t C X)
include h

theorem distinct {i} (hi : i ∈ X) : i ≠ t := fun eq => h.out (eq ▸ hi)

theorem cheap (u) (ut : H.Adj u t) : layerCost C u ≤ p := by
  by_contra! expensive
  have pay := branch_one h.base h.two (H := H) (t := t) (X := {u})
    (by intro i hi no; exact (no ((mem_singleton.mp hi).symm ▸ ut)).elim) C (by simpa)
  apply h.bad
  apply branch_split h.base h.two (singleton_subset_iff.mpr (h.near u ut))
    ((SquareFan.edge ut).branch h.base h.two) _ pay h.rich
  intro i hi far
  obtain ⟨a,b,ne,ta,tb,ai,bi⟩ := h.ways i (h.distinct (mem_sdiff.mp hi).1) far
  by_cases e : a = u
  · exact ⟨b,mem_sdiff.mpr ⟨h.near b tb.symm,by simp [show b ≠ u from e ▸ ne.symm]⟩,bi.symm,tb.symm⟩
  exact ⟨a,mem_sdiff.mpr ⟨h.near a ta.symm,by simp [e]⟩,ai.symm,ta.symm⟩

theorem far {i} (hi : p < layerCost C i) : ¬ H.Adj i t :=
  fun e => (not_le_of_gt hi) (h.cheap i e)

theorem target : layerCost C t ≤ p := by
  by_contra! big
  exact h.bad (((SquareFan.empty (H := H) (t := t)).branch h.base h.two) C (by simpa))

theorem residual {Y : Finset I} (sub : Y ⊆ X)
    (via : BranchVia H t (X \ Y)) (pay : Solvable (G □ H) (branchStock C Y) (r,t)) :
    (Y.card+1)*p < layerCost C t + ∑ i ∈ Y,layerCost C i := by
  have low := exterior_cost h.base h.two _ via (branchStock C (X \ Y))
    (fun win => h.bad (two_payments (Finset.disjoint_left.mpr fun _ hy hx =>
      (mem_sdiff.mp hx).2 hy) pay win))
  have le : (∑ i ∈ X \ Y,layerCost C i) ≤ (X \ Y).card*p := by
    refine le_trans (le_of_eq ?_) low
    exact sum_congr rfl fun i hi => by simp [layerCost,branchStock,hi]
  have high := h.rich
  rw [← sum_sdiff sub,← card_sdiff_add_card_eq_card sub,add_assoc,add_mul] at high
  omega
end OddFailure
end Pebbling
#print axioms Pebbling.odd_reduce
#print axioms Pebbling.OddFailure.residual
