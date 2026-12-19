import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/- OpenAI Codex. Scalar inequalities in the small-radius comparison. -/
namespace GoodmanResearch.SaddleLoss

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem imagShift (x y b u v : K) (hx : 1 ≤ 2*x)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (oldSq : u^2=x^2+y^2) (newSq : v^2=x^2+(y+b)^2) :
    v-u ≤ 2*|y| * |b|+b^2 := by
  have ux : x ≤ u := by nlinarith [sq_nonneg y]
  have vx : x ≤ v := by nlinarith [sq_nonneg (y+b)]
  have yb : y*b ≤ |y| * |b| := by
    rcases le_total 0 b with h | h
    · exact mul_le_mul (le_abs_self y) (le_abs_self b) h (abs_nonneg y)
    · rw [← neg_mul_neg y b]
      exact mul_le_mul (neg_le_abs y) (neg_le_abs b) (neg_nonneg.mpr h) (abs_nonneg y)
  by_cases h : u ≤ v
  · have h₁ : 0 ≤ (v-u)*(v+u-1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hab := mul_nonneg (abs_nonneg y) (abs_nonneg b)
    nlinarith [sq_nonneg b]

theorem absorb (M R h δ c e : K)
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (err : 2*e ≤ δ+c*h)
    (loss : M ≤ R-δ-c*h+e) : M ≤ R := by
  linarith [mul_nonneg hc hh]

#print axioms imagShift
#print axioms absorb
end GoodmanResearch.SaddleLoss
