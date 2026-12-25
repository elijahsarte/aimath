import FivePairs
import Potential
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Config V} {u v : V}

theorem wave_edge (edge : G.Adj u v) (pos : 0 < D v) (reach : Produces G D (pile u 2)) :
    Produces G D (pile v 2) := by
  by_contra no
  have keep (B : Config V) (moves : Moves G D B) : 0 < B v := by
    induction moves with
    | refl => exact pos
    | tail path step ih =>
      cases step with
      | @move R i j e =>
        by_cases eq : i = v
        · subst i
          exact (no ⟨R,by rw [add_comm]; exact path⟩).elim
        simp [pile,Ne.symm eq] at ih
        simp only [Pi.add_apply]
        omega
  obtain ⟨R,path⟩ := reach
  have live := keep _ path
  simp [pile,edge.ne.symm] at live
  apply no
  have go : Produces G D (R+pile v 1) := by
    apply Produces.trans (D := R+pile u 2)
    · exact ⟨0,by simpa [add_comm] using path⟩
    exact (Produces.of_le (le_refl R)).add (Produces.move edge)
  refine go.trans (Produces.of_le ?_)
  intro z
  by_cases e : z = v <;> simp [pile,e]; omega

end Pebbling
#print axioms Pebbling.wave_edge
