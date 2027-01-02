import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/- OpenAI Codex. Dual certificate for transferring excess phase weights. -/
namespace GoodmanResearch
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Process high coefficients first. The terminal coefficient absorbs
the remaining weight without imposing any recurrence there. -/
theorem phase_descent (n : ℕ) (x B W d e T u v : ℕ → K)
    (pos : ∀ i ≤ n, 0 ≤ x i)
    (start : d 0 = 0) (start' : e 0 = 0)
    (recurrence : ∀ i < n, x i ≤ u i*x (i+1) + v i*x (i+2))
    (excess : ∀ i < n, T i = max 0 (B i + d i - W i))
    (first : ∀ i < n, d (i+1) = u i*T i + e i)
    (second : ∀ i < n, e (i+1) = v i*T i)
    (terminal : B n + d n ≤ W n) (stop : e n*x (n+1) = 0) :
    (∑ i ∈ range (n+1), B i*x i) ≤ ∑ i ∈ range (n+1), W i*x i := by
  let P := fun i => d i*x i + e i*x (i+1)
  have step : ∀ i ∈ range n, B i*x i - W i*x i ≤ P (i+1) - P i := by
    intro i hi
    have h := mem_range.mp hi
    have ht : 0 ≤ T i := by rw [excess i h]; exact le_max_left _ _
    have hb : B i + d i - W i ≤ T i := by rw [excess i h]; exact le_max_right _ _
    apply le_sub_iff_add_le.mpr
    calc
      _ = (B i + d i - W i)*x i + e i*x (i+1) := by dsimp [P]; ring
      _ ≤ T i*(u i*x (i+1) + v i*x (i+2)) + e i*x (i+1) :=
        add_le_add_left ((mul_le_mul_of_nonneg_right hb (pos i h.le)).trans
          (mul_le_mul_of_nonneg_left (recurrence i h) ht)) _
      _ = P (i+1) := by dsimp [P]; rw [first i h, second i h]; ring
  have total := sum_le_sum step
  rw [sum_range_sub, sum_sub_distrib] at total
  have last : P n ≤ W n*x n - B n*x n := by
    dsimp [P]
    rw [stop, add_zero, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr
      (by rw [add_comm]; exact terminal)) (pos n le_rfl)
  have zero : P 0 = 0 := by simp [P,start,start']
  rw [zero,sub_zero] at total
  rw [sum_range_succ, sum_range_succ]
  apply sub_nonpos.mp
  calc
    _ = ((∑ i ∈ range n, B i*x i) - ∑ i ∈ range n, W i*x i) -
        (W n*x n - B n*x n) := by ring
    _ ≤ 0 := sub_nonpos.mpr (total.trans last)

#print axioms phase_descent
end GoodmanResearch
