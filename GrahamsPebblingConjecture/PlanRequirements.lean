import MovePlans

/-! One checked move plan can certify every configuration that dominates
its backward-computed stock requirement. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V]

def planRequirements (r : V) : List (MoveBatch V) → Config V
  | [] => pile r 1
  | move :: rest => planRequirements r rest - pile move.destination move.packets +
      pile move.source (2 * move.packets)

theorem plan_requirements_solve {G : SimpleGraph V} (r : V) (moves : List (MoveBatch V))
    (edges : ∀ move ∈ moves, G.Adj move.source move.destination) :
    Solvable G (planRequirements r moves) r := by
  induction moves with
  | nil =>
      exact Produces.of_le (le_refl (pile r 1))
  | cons move rest ih =>
      let needed := planRequirements r rest
      let kept := needed - pile move.destination move.packets
      have sent : Produces G (kept + pile move.source (2 * move.packets))
          (kept + pile move.destination move.packets) :=
        (Produces.of_le (le_refl kept)).add (Produces.pairs (edges move (by simp)) move.packets)
      have enough : needed ≤ kept + pile move.destination move.packets := by
        intro v
        change needed v ≤ needed v - pile move.destination move.packets v +
          pile move.destination move.packets v
        omega
      exact sent.trans ((Produces.of_le enough).trans (ih (fun step mem => edges step (by simp [mem]))))

end Pebbling
