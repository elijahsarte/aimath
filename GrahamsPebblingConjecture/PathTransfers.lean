import PacketRouting
import PathWeights

/-! Pooling across arbitrary assigned destinations on a single weighted path
gives a legal integer solvability certificate. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Each source sends packets to its independently chosen destination. The
resulting stock solves the target if it meets a simple path's weight threshold. -/
theorem path_transfers_solve {G : SimpleGraph V} {x r : V} (C : Config V)
    (dest : V → V) (route : ∀ v, G.Walk v (dest v)) (path : G.Walk x r) (simple : path.IsPath)
    (enough : 2 ^ path.length ≤ walkWeight
      (∑ v, pile (dest v) (C v / 2 ^ (route v).length)) path) :
    Solvable G C r := by
  let sent (v : V) := C v / 2 ^ (route v).length
  have each (v : V) : Produces G (pile v (C v)) (pile (dest v) (sent v)) := by
    apply Produces.trans _ (packets_along_walk (route v) (sent v))
    apply Produces.of_le
    intro w
    by_cases h : w = v
    · subst w
      simpa [pile, sent, Nat.mul_comm] using Nat.div_mul_le_self (C v) (2 ^ (route v).length)
    · simp [pile, h]
  have source : (∑ v, pile v (C v)) = C := by
    ext w
    simp [Finset.sum_apply, pile]
  have transfer := Produces.sum univ _ _ (fun v _ => each v)
  rw [source] at transfer
  exact transfer.trans (path_weight_solves path simple enough)

end Pebbling
