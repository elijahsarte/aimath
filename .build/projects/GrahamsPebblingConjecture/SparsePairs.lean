import SparseDegree

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {I : Type*} [DecidableEq I] {H : SimpleGraph I} {t i j w : I}
    {Q : Config I}

theorem empty_target (fail : ¬ Solvable H Q t) : Q t = 0 := by
  by_contra h
  apply fail
  apply Produces.of_le
  intro z
  by_cases e : z = t
  · subst z; simp [pile]; omega
  simp [pile,e]

theorem no_direct (fail : ¬ Solvable H Q t) (big : 2 ≤ Q i) (a : H.Adj i t) : False := by
  apply fail
  refine (Produces.of_le ?_).trans (Produces.move a)
  intro z
  by_cases e : z = i <;> simp [pile,e,big]

theorem sparse_pair (fail : ¬ Solvable H Q t)
    (big : 2 ≤ Q i) (a : H.Adj i w) (b : H.Adj w t) :
    Q w = 0 ∧ Q i ≤ 3 ∧ ∀ j, 2 ≤ Q j → H.Adj j w → i = j := by
  have combine := ((Produces.move a).add (Produces.move a))
  rw [RootTree.join_pile,RootTree.join_pile] at combine
  refine ⟨?_,?_,?_⟩
  · by_contra h
    apply fail
    have first := (Produces.move a).add (Produces.of_le (le_refl (pile w 1)))
    rw [RootTree.join_pile] at first
    refine (Produces.of_le ?_).trans (first.trans (Produces.move b))
    intro z
    by_cases e : z = i
    · subst z; simp [pile,a.ne,big]
    by_cases g : z = w
    · subst z; simp [pile,a.ne.symm]; omega
    simp [pile,e,g]
  · by_contra h
    apply fail
    refine (Produces.of_le ?_).trans (combine.trans (Produces.move b))
    intro z
    by_cases e : z = i
    · subst z; simp [pile]; omega
    simp [pile,e]
  intro j large edge
  by_contra ne
  apply fail
  have both := (Produces.move a).add (Produces.move edge)
  rw [RootTree.join_pile] at both
  refine (Produces.of_le ?_).trans (both.trans (Produces.move b))
  intro z
  by_cases e : z = i
  · subst z; simp [pile,ne,big]
  by_cases g : z = j
  · subst z; simp [pile,Ne.symm ne,large]
  simp [pile,e,g]

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.sparse_pair
