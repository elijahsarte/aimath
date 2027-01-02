import RadiusSmall
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r i w : V} {p : ℕ} {C : Config V}

theorem radius_four (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (fail : ¬ Produces G C (pile r 2)) (room : p+4 ≤ ∑ z,C z)
    (hi : 2 ≤ C i) (a : G.Adj i w) (b : G.Adj w r) :
    C i ≤ 3 ∧ ∀ j, 2 ≤ C j → G.Adj j w → i = j := by
  constructor
  · by_contra h
    have both := (Produces.move a).add (Produces.move a)
    rw [RootTree.join_pile,RootTree.join_pile] at both
    apply short_payment base fail _ _ (both.trans (Produces.move b))
    · simpa [pile] using room
    intro z
    by_cases e : z = i
    · subst z; simp [pile]; omega
    simp [pile,e]
  intro j hj edge
  by_contra ne
  have both := (Produces.move a).add (Produces.move edge)
  rw [RootTree.join_pile] at both
  apply short_payment base fail _ _ (both.trans (Produces.move b))
  · simpa [pile,Pi.add_apply,sum_add_distrib] using room
  intro z
  by_cases e : z = i
  · subst z; simp [pile,ne,hi]
  by_cases g : z = j
  · subst z; simp [pile,Ne.symm ne,hj]
  simp [pile,e,g]

end Pebbling
#print axioms Pebbling.radius_four
