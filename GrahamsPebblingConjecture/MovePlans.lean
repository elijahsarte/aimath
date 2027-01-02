import Pebbling

/-! Exact replay accepts integer move batches only when their edge and stock
requirements hold. Acceptance gives a sequence of ordinary pebbling moves. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V]

structure MoveBatch (V : Type*) where
  source : V
  destination : V
  packets : ℕ

def batchResult (C : Config V) (move : MoveBatch V) : Config V :=
  Function.update C move.source (C move.source - 2 * move.packets) +
    pile move.destination move.packets

theorem legal_batch_produces {G : SimpleGraph V} (C : Config V) (move : MoveBatch V)
    (edge : G.Adj move.source move.destination) (budget : 2 * move.packets ≤ C move.source) :
    Produces G C (batchResult C move) := by
  let rest := Function.update C move.source (C move.source - 2 * move.packets)
  have start : rest + pile move.source (2 * move.packets) = C := by
    ext v
    by_cases h : v = move.source
    · rw [h]
      simp [rest, pile, Nat.sub_add_cancel budget]
    · simp [rest, pile, h]
  have route := (Produces.of_le (G := G) (le_refl rest)).add (Produces.pairs edge move.packets)
  rw [start] at route
  exact route

def replayBatches (G : SimpleGraph V) [DecidableRel G.Adj] (stock : Config V) :
    List (MoveBatch V) → Option (Config V)
  | [] => some stock
  | move :: rest =>
      if G.Adj move.source move.destination ∧ 2 * move.packets ≤ stock move.source then
        replayBatches G (batchResult stock move) rest
      else none

theorem replay_batches_produces {G : SimpleGraph V} [DecidableRel G.Adj]
    (moves : List (MoveBatch V)) {C D : Config V} (accepted : replayBatches G C moves = some D) :
    Produces G C D := by
  induction moves generalizing C with
  | nil =>
      simp [replayBatches] at accepted
      exact Produces.of_le (le_of_eq accepted.symm)
  | cons head tail ih =>
      by_cases h : G.Adj head.source head.destination ∧ 2 * head.packets ≤ C head.source
      · simp only [replayBatches, ite_eq_left h] at accepted
        exact (legal_batch_produces C head h.1 h.2).trans (ih accepted)
      · simp [replayBatches, h] at accepted

theorem replay_batches_solves {G : SimpleGraph V} [DecidableRel G.Adj]
    (moves : List (MoveBatch V)) {C D : Config V} {r : V}
    (accepted : replayBatches G C moves = some D) (arrived : 1 ≤ D r) :
    Solvable G C r := by
  apply (replay_batches_produces moves accepted).trans
  apply Produces.of_le
  intro v
  by_cases hv : v = r
  · simpa [hv, pile] using arrived
  · simp [pile, hv]

end Pebbling
