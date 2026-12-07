import OriginalLemke
import MovePlans

/-! Replay concrete certificates using the same row-major labels as the exact search. -/

namespace Pebbling

abbrev LemkeSite := Fin 8 × Fin 8

instance : DecidableRel originalLemkeSquare.Adj := by
  intro x y
  unfold originalLemkeSquare
  rw [SimpleGraph.boxProd_adj]
  unfold originalLemke
  infer_instance

def lemkeSite (label : ℕ) : LemkeSite :=
  (Fin.ofNat 8 (label / 8), Fin.ofNat 8 (label % 8))

def encodedLemkeStock : List (ℕ × ℕ) → Config LemkeSite
  | [] => 0
  | (label, stock) :: rest => pile (lemkeSite label) stock + encodedLemkeStock rest

def encodedLemkePlan (moves : List (ℕ × ℕ × ℕ)) : List (MoveBatch LemkeSite) :=
  moves.map (fun (x, y, q) => ⟨lemkeSite x, lemkeSite y, q⟩)

def lemkePlanAccepts (root : ℕ) (stock : List (ℕ × ℕ)) (moves : List (ℕ × ℕ × ℕ)) : Bool :=
  match replayBatches originalLemkeSquare (encodedLemkeStock stock) (encodedLemkePlan moves) with
  | some final => decide (1 ≤ final (lemkeSite root))
  | none => false

theorem lemke_encoded_plan_solves (root : ℕ) (stock : List (ℕ × ℕ)) (moves : List (ℕ × ℕ × ℕ))
    (accepted : lemkePlanAccepts root stock moves = true) :
    Solvable originalLemkeSquare (encodedLemkeStock stock) (lemkeSite root) := by
  unfold lemkePlanAccepts at accepted
  split at accepted
  next final replayed =>
    exact replay_batches_solves (encodedLemkePlan moves) replayed (of_decide_eq_true accepted)
  next => simp at accepted

end Pebbling
