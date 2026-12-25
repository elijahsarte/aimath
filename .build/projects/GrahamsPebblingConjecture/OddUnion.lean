import ExteriorCost
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

def OddBranch (G : SimpleGraph V) (r : V) (p : ℕ) (H : SimpleGraph I) (t : I)
    (X : Finset I) : Prop :=
  ∀ C : Config (V × I), (X.card+1)*p < layerCost C t + ∑ i ∈ X,layerCost C i →
    Produces (G □ H) C (pile (r,t) 2)

def BranchVia (H : SimpleGraph I) (t : I) (X : Finset I) : Prop :=
  ∀ i ∈ X, ¬ H.Adj i t → ∃ w ∈ X, H.Adj i w ∧ H.Adj w t

omit [Fintype I] in
theorem branch_one (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    {X : Finset I} (via : BranchVia H t X) (C : Config (V × I))
    (high : X.card*p < ∑ i ∈ X,layerCost C i) :
    Solvable (G □ H) (fun z => if z.2 ∈ X then C z else 0) (r,t) := by
  by_contra no
  have bound := exterior_cost base two X via _ no
  apply (not_le_of_gt high)
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro i hi
  simp [layerCost,hi]

omit [Fintype I] in
theorem OddBranch.union (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    {X Y : Finset I} (hx : OddBranch G r p H t X) (hy : OddBranch G r p H t Y)
    (vx : BranchVia H t X) (vy : BranchVia H t Y) (dis : Disjoint X Y) :
    OddBranch G r p H t (X ∪ Y) := by
  intro C high
  rw [card_union_of_disjoint dis,sum_union dis,add_mul,add_mul,one_mul] at high
  by_cases x : X.card*p < ∑ i ∈ X,layerCost C i
  · by_cases y : Y.card*p < ∑ i ∈ Y,layerCost C i
    · have both := (branch_one base two vx C x).add (branch_one base two vy C y)
      rw [unit_pair] at both
      refine (Produces.of_le ?_).trans both
      intro z
      by_cases hz : z.2 ∈ X
      · simp [hz,Finset.disjoint_left.mp dis hz]
      by_cases hyz : z.2 ∈ Y <;> simp [hz,hyz]
    exact hx C (by rw [add_mul,one_mul]; omega)
  exact hy C (by rw [add_mul,one_mul]; omega)

theorem OddBranch.finish {X : Finset I} (h : OddBranch G r p H t X)
    (eq : X = univ.erase t) (C : Config (V × I)) (high : Fintype.card I*p < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  subst X
  apply h C
  rw [card_erase_add_one (mem_univ t),card_univ,add_comm,
    sum_erase_add _ _ (mem_univ t)]
  unfold ceilingMass at high
  rw [Fintype.sum_prod_type,sum_comm] at high
  exact high
end Pebbling
#print axioms Pebbling.branch_one
#print axioms Pebbling.OddBranch.union
#print axioms Pebbling.OddBranch.finish
