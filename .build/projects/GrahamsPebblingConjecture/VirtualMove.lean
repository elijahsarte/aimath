import PentagonDegree
namespace Pebbling
open Finset SimpleGraph
variable {I : Type*} [DecidableEq I] {H : SimpleGraph I} {i t : I}

theorem virtual_move (R : Config I) (win : Solvable H (R+pile i 2) t) :
    ∃ j, (j = i ∨ H.Adj i j) ∧ Solvable H (R+pile j 1) t := by
  obtain ⟨L,path⟩ := win
  suffices ∀ A, Moves H A (pile t 1+L) → ∀ B, A = B+pile i 2 →
      ∃ j, (j = i ∨ H.Adj i j) ∧ Solvable H (B+pile j 1) t from
    this _ path R rfl
  intro A route
  induction route using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro B eq
    refine ⟨i,Or.inl rfl,Produces.of_le ?_⟩
    intro z
    have h := congrFun eq z
    by_cases e : z = i
    · subst z
      by_cases g : i = t <;> simp [pile,g]
    simp [pile,e] at h ⊢
    omega
  | head step tail ih =>
    intro B eq
    cases step with
    | @move S v w edge =>
      by_cases vi : v = i
      · subst v
        have same : S = B := add_right_cancel eq
        subst S
        exact ⟨w,Or.inr edge,L,tail⟩
      let U := B - pile v 2
      have splitB : B = U + pile v 2 := by
        ext z
        have h := congrFun eq z
        by_cases e : z = v
        · subst z
          simp [pile,vi,U] at h ⊢
          omega
        simp [pile,e,U]
      have splitS : S = U + pile i 2 := by
        apply add_right_cancel (b := pile v 2)
        rw [eq,splitB,add_right_comm]
      obtain ⟨j,hj,sol⟩ := ih (U+pile w 1) (by rw [splitS,add_right_comm])
      refine ⟨j,hj,Produces.trans ?_ sol⟩
      rw [splitB]
      exact ((Produces.of_le (le_refl U)).add (Produces.move edge)).add (Produces.of_le le_rfl)
end Pebbling
#print axioms Pebbling.virtual_move
