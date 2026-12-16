import SquareFan
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)} {X Y : Finset I}

def branchStock (C : Config (V × I)) (X : Finset I) : Config (V × I) :=
  fun z => if z.2 ∈ X then C z else 0

omit [Fintype V] in
theorem two_payments (dis : Disjoint X Y)
    (left : Solvable (G □ H) (branchStock C X) (r,t))
    (right : Solvable (G □ H) (branchStock C Y) (r,t)) :
    Produces (G □ H) C (pile (r,t) 2) := by
  have both := left.add right
  rw [unit_pair] at both
  refine (Produces.of_le ?_).trans both
  intro z
  by_cases hz : z.2 ∈ X
  · simp [branchStock,hz,Finset.disjoint_left.mp dis hz]
  by_cases hyz : z.2 ∈ Y <;> simp [branchStock,hz,hyz]

theorem branch_split (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (sub : Y ⊆ X) (odd : OddBranch G r p H t Y) (via : BranchVia H t (X \ Y))
    (pay : Solvable (G □ H) (branchStock C Y) (r,t))
    (high : (X.card+1)*p < layerCost C t + ∑ i ∈ X,layerCost C i) :
    Produces (G □ H) C (pile (r,t) 2) := by
  by_cases h : (X \ Y).card*p < ∑ i ∈ X \ Y,layerCost C i
  · exact two_payments (Finset.disjoint_left.mpr fun _ hy hx => (mem_sdiff.mp hx).2 hy)
      pay (branch_one base two via C h)
  apply odd C
  rw [← sum_sdiff sub,← card_sdiff_add_card_eq_card sub,add_assoc,add_mul] at high
  omega

theorem pair_payment (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    {i j u : I} (ne : i ≠ j) (iu : H.Adj i u) (ju : H.Adj j u) (ut : H.Adj u t)
    (hi : p < layerCost C i) (hj : p < layerCost C j) :
    Solvable (G □ H) (branchStock C {i,j}) (r,t) := by
  apply common_gateway ne iu ju ut
  · have eq : fiberAt (branchStock C {i,j}) i = fiberAt C i := by ext; simp [fiberAt,branchStock]
    rw [eq]
    exact two _ hi
  have eq : fiberAt (branchStock C {i,j}) j = fiberAt C j := by ext; simp [fiberAt,branchStock]
  rw [eq]
  exact two _ hj
end Pebbling
#print axioms Pebbling.branch_split
#print axioms Pebbling.pair_payment
