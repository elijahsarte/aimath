import Pebbling
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- OpenAI Codex. Count pairs outside the holes and individual units inside. -/
namespace Pebbling.HoleWeights
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x r : V} {p : ℕ}

def value (H : Finset V) (w : V → ℕ) (v : V) (n : ℕ) :=
  (if v ∈ H then n else n/2) * w v

def total (H : Finset V) (w : V → ℕ) (C : Config V) :=
  ∑ v, value H w v (C v)

private theorem change_at (H : Finset V) (w : V → ℕ)
    (C : Config V) (v : V) (m : ℕ) :
    total H w (C + pile v m) + value H w v (C v) =
    total H w C + value H w v (C v+m) := by
  have aux (n : ℕ) : value H w v n =
      ∑ u, if u = v then value H w v n else 0 := by simp
  unfold total
  rw [aux (C v),aux (C v+m),← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : u = v <;> simp [h,pile,add_comm]

theorem bound (H : Finset V) (w : V → ℕ) (root : r ∈ H)
    (edge : ∀ v u, G.Adj v u → w u ≤ if v ∈ H then 2*w v else w v)
    (C : Config V) (sol : Solvable G C r) : w r ≤ total H w C := by
  obtain ⟨R,path⟩ := sol
  have decrease {A B : Config V} (moves : Moves G A B) : total H w B ≤ total H w A := by
    induction moves with
    | refl => exact le_rfl
    | tail _ step ih =>
      apply le_trans _ ih
      cases step with
      | @move F v u e =>
        have out := change_at H w F v 2
        have inn := change_at H w F u 1
        have inc : value H w u (F u+1) ≤ value H w u (F u) + w u := by
          unfold value
          rw [← Nat.succ_mul]
          apply Nat.mul_le_mul_right
          split <;> omega
        have dec : value H w v (F v) + w u ≤ value H w v (F v+2) := by
          apply le_trans (Nat.add_le_add_left (edge v u e) _)
          by_cases h : v ∈ H
          · simp [value,h,add_mul]
          · simp [value,h,show (F v+2)/2 = F v/2+1 by omega,add_mul]
        omega
  have h := single_le_sum (f:=fun v => value H w v ((pile r 1 + R) v))
    (fun i _ => Nat.zero_le _) (mem_univ r)
  apply le_trans _ (h.trans (decrease path))
  simp [pile,value,root,add_mul]

theorem hole_cut (hg : Sufficient G p) (H : Finset V) (w : V → ℕ)
    (root : r ∈ H) (src : x ∉ H)
    (edge : ∀ v u, G.Adj v u → w u ≤ if v ∈ H then 2*w v else w v)
    (q : ℕ) (gap : q*w x < w r) :
    Fintype.card V + 2*q < p + H.card := by
  let C : Config V := fun v => if v=x then 2*q+1 else if v ∈ H then 0 else 1
  have mass : (∑ v, C v) + H.card = Fintype.card V + 2*q := by
    have eq : (∑ v,C v) + (∑ v, if v ∈ H then 1 else 0) =
        (∑ _v : V,(1:ℕ)) + ∑ v : V, if v=x then 2*q else 0 := by
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases h : v=x
      · simp [C,h,src,add_comm]
      by_cases b : v ∈ H <;> simp [C,h,b]
    simpa using eq
  have eq : total H w C = ∑ v : V, if v=x then q*w x else 0 := by
    apply sum_congr rfl
    intro v _
    by_cases h : v=x
    · simp [value,C,h,src,show (2*q+1)/2=q by omega]
    by_cases b : v ∈ H <;> simp [C,h,b,value]
  by_contra! bad
  have h := bound H w root edge C (hg C (by omega) r)
  rw [eq] at h
  simp at h
  exact gap.not_ge h

#print axioms bound
#print axioms hole_cut
end Pebbling.HoleWeights
