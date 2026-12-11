import MovePlans
import PacketRouting

/-! One checked move plan can certify every configuration that dominates
its backward-computed stock requirement. -/

namespace Pebbling

open Finset SimpleGraph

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

/-- Buy the missing stock along walks from a common source while preserving
the part of that source's pile required by the plan. -/
theorem purchase_configuration [Fintype V] {G : SimpleGraph V} (a : V)
    (path : ∀ v, G.Walk a v) (C D : Config V)
    (budget : D a + (∑ v, 2 ^ (path v).length * (if v = a then 0 else D v - C v)) ≤ C a) :
    Produces G C D := by
  let missing : Config V := fun v => if v = a then 0 else D v - C v
  let reserve : Config V := fun v => if v = a then D v else C v
  let price := ∑ v, 2 ^ (path v).length * missing v
  have paid : Produces G (pile a price) missing := by
    have sent := Produces.sum (univ : Finset V) _ _ (fun v _ => packets_along_walk (path v) (missing v))
    have source : (∑ v, pile a (2 ^ (path v).length * missing v)) = pile a price := by
      ext x
      by_cases hx : x = a <;> simp [Finset.sum_apply, pile, price, hx]
    have destination : (∑ v, pile v (missing v)) = missing := by
      ext x
      simp [Finset.sum_apply, pile]
    rwa [source, destination] at sent
  have available : pile a price + reserve ≤ C := by
    intro v
    by_cases hv : v = a
    · subst v
      simpa [pile, reserve, price, missing, Nat.add_comm] using budget
    · simp [pile, reserve, hv]
  have covered : D ≤ missing + reserve := by
    intro v
    by_cases hv : v = a <;> simp [missing, reserve, hv]
    omega
  exact (Produces.of_le available).trans
    ((paid.add (Produces.of_le (le_refl reserve))).trans (Produces.of_le covered))

theorem paid_plan_solves [Fintype V] {G : SimpleGraph V} (a r : V)
    (path : ∀ v, G.Walk a v) (C : Config V) (moves : List (MoveBatch V))
    (edges : ∀ move ∈ moves, G.Adj move.source move.destination)
    (budget : planRequirements r moves a + (∑ v, 2 ^ (path v).length *
      (if v = a then 0 else planRequirements r moves v - C v)) ≤ C a) : Solvable G C r :=
  (purchase_configuration a path C (planRequirements r moves) budget).trans
    (plan_requirements_solve r moves edges)

end Pebbling
