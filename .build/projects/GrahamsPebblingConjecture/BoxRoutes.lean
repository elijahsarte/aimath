import BoxCover
import PrismSeed

namespace Pebbling.Box
open Finset SimpleGraph

instance : DecidableRel originalLemke.Adj := by
  intro x y
  unfold originalLemke
  infer_instance

def decode (n : ℕ) (C : Stock) : Stock :=
  if n = 1 then C else oddCore C

def goal (G : SimpleGraph (Fin 8)) (r : Fin 8) (n : ℕ) (C : Stock) : Prop :=
  Produces G (decode n C) (pile r n)

def runPlan (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (r : Fin 8) (n : ℕ) (w : Cap) (plan : List (MoveBatch (Fin 8))) : Bool :=
  match replayBatches G (decode n (read w)) plan with
  | none => false
  | some D => decide (n ≤ D r)

theorem route {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj] {r : Fin 8} {n : ℕ}
    (w : Cap) (plan : List (MoveBatch (Fin 8))) (ok : runPlan G r n w plan = true)
    (C : Stock) (le : read w ≤ C) : goal G r n C := by
  have enough : decode n (read w) ≤ decode n C := by
    intro x
    have h : read w x ≤ C x := le x
    unfold decode
    split
    · exact h
    · simp only [oddCore]
      omega
  apply (Produces.of_le enough).trans
  unfold runPlan at ok
  split at ok
  · contradiction
  next D success =>
    apply (replay_batches_produces plan success).trans
    apply Produces.of_le
    intro x
    by_cases e : x = r
    · subst x
      simpa [pile] using of_decide_eq_true ok
    · simp [pile,e]

theorem same_mass (C : Stock) (w : Cap) (le : read w ≤ C)
    (eq : (∑ x, C x) = sum w) : C = read w := by
  rw [← read_sum] at eq
  ext x
  by_contra ne
  have h := sum_lt_sum (s := univ) (f := read w) (g := C)
    (fun y _ => le y) ⟨x,mem_univ _,lt_of_le_of_ne (le x) (Ne.symm ne)⟩
  omega

end Pebbling.Box
