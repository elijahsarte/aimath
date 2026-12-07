import PacketRouting
import PathWeights

/-! Pooling across arbitrary assigned destinations on a single weighted path
gives a legal integer solvability certificate. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Each source sends packets to its independently chosen destination. The
resulting stock solves the target if it meets a simple path's weight threshold. -/
theorem path_transfers_solve {G : SimpleGraph V} {x r : V} (C : Config V)
    (dest : V → V) (route : ∀ v, G.Walk v (dest v)) (path : G.Walk x r) (simple : path.IsPath)
    (enough : 2 ^ path.length ≤ walkWeight
      (∑ v, pile (dest v) (C v / 2 ^ (route v).length)) path) :
    Solvable G C r :=
  (independent_walks_produce C dest route).trans (path_weight_solves path simple enough)

end Pebbling
