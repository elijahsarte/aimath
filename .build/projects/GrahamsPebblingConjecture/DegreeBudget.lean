import BlockedOdd
import BlockedPentagon

namespace Pebbling.BlockedRows
open Finset SimpleGraph
variable {I : Type*} [DecidableEq I] [Fintype I] {H : SimpleGraph I} [DecidableRel H.Adj]

def degree (H : SimpleGraph I) [DecidableRel H.Adj] (i : I) :=
  (univ.filter (H.Adj i)).card

theorem blocked_card {B : Finset I} {i : I} (h : blocked H B i) :
    degree H i ≤ B.card := by
  by_cases all : ∀ j, H.Adj i j → j ∈ B
  · exact card_le_card (show univ.filter (H.Adj i) ⊆ B from
      fun j hj => all j (mem_filter.mp hj).2)
  push Not at all
  obtain ⟨j,edge,out⟩ := all
  obtain ⟨inside,uniq⟩ := h j edge out
  have sub : insert i (univ.filter (H.Adj i)) ⊆ insert j B := by
    intro k hk
    rcases mem_insert.mp hk with e|adj
    · subst k
      exact mem_insert_of_mem inside
    by_cases b : k ∈ B
    · exact mem_insert_of_mem b
    exact mem_insert.mpr (Or.inl (uniq k (mem_filter.mp adj).2 b).symm)
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp),card_insert_of_notMem out] at le
  unfold degree
  omega

def cutoff (H : SimpleGraph I) [DecidableRel H.Adj] (cap : I → ℕ) (a d : ℕ) (i : I) :=
  if degree H i < d then cap i else min a (cap i)

theorem budget_le (B : Finset I) (cap : I → ℕ) (a : ℕ) {d : ℕ} (small : B.card < d) :
    (∑ i, budget H B cap a i) ≤ ∑ i, cutoff H cap a d i := by
  classical
  apply sum_le_sum
  intro i _
  unfold budget cutoff
  split
  · rename_i h
    have le := blocked_card h
    rw [ite_eq_left (by omega : degree H i < d)]
  split <;> omega

theorem test (cap : I → ℕ) (a c p T d : ℕ)
    (large : c*(p-1)+4*Fintype.card I < T+d)
    (small : c*(∑ i, cutoff H cap a d i)+4*Fintype.card I < T)
    (B : Finset I) :
    c*min (p-1) (∑ i, budget H B cap a i) + 4*Fintype.card I < T+B.card := by
  by_cases s : B.card < d
  · have le := Nat.mul_le_mul_left c ((min_le_right (p-1) _).trans
      (budget_le (H := H) B cap a s))
    omega
  have le := Nat.mul_le_mul_left c (min_le_left (p-1) (∑ i, budget H B cap a i))
  omega

end Pebbling.BlockedRows
#print axioms Pebbling.BlockedRows.test
