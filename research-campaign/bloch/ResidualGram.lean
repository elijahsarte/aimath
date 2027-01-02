import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- OpenAI Codex. A certificate for the linear residual objective. -/
namespace BlochFresh.ResidualGram
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def residual (F : I → J → ℚ) (r : I → ℚ) (w : J → ℚ) (i : I) :=
  r i + ∑ j, F i j * w j

def normal (F : I → J → ℚ) (r : I → ℚ) (w : J → ℚ) (j : J) :=
  ∑ i, residual F r w i * F i j

theorem optimal (F : I → J → ℚ) (r : I → ℚ) (w : J → ℚ)
    (dual : ∀ j, 0 ≤ normal F r w j)
    (comp : ∀ j, normal F r w j * w j = 0)
    (v : J → ℚ) (hv : ∀ j, 0 ≤ v j) :
    (∑ i, residual F r w i ^ 2) +
      (∑ i, (residual F r v i - residual F r w i)^2) ≤
      ∑ i, residual F r v i ^ 2 := by
  have inner : 0 ≤ ∑ i, residual F r w i * (residual F r v i - residual F r w i) := by
    have diff (i : I) : residual F r v i - residual F r w i =
        ∑ j, F i j * (v j - w j) := by
      simp [residual, mul_sub, sum_sub_distrib]
    simp_rw [diff, mul_sum]
    rw [sum_comm]
    apply sum_nonneg
    intro j _
    simp_rw [← mul_assoc, ← sum_mul]
    change 0 ≤ normal F r w j * (v j - w j)
    rw [mul_sub, comp, sub_zero]
    exact mul_nonneg (dual j) (hv j)
  rw [← sum_add_distrib, ← sub_nonneg, ← sum_sub_distrib]
  have h := mul_nonneg (by decide : (0 : ℚ) ≤ 2) inner
  rw [mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  ring

#print axioms optimal
end BlochFresh.ResidualGram
