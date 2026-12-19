import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- OpenAI Codex. Scalar matching bound used in hook_covariance.md. -/
namespace Goodman.HookMatching

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem norm_identity (t a b : K) :
    a^2 + b^2 - ((t*a + (1-t^2)*b)^2 + (t*b)^2) =
      (1-t^2)*(a-t*b)^2 := by
  ring

/-- Product of all pair means. -/
def means : List K → K
  | [] => 1
  | t :: ts => t * means ts

/-- Sum obtained by replacing each individual factor t by 1-t² in turn. -/
def marked : List K → K
  | [] => 0
  | t :: ts => t * marked ts + (1-t^2)*means ts

theorem norm_bound (ts : List K) (h : ∀ t ∈ ts, t^2 ≤ 1) :
    (marked ts)^2 + (means ts)^2 ≤ 1 := by
  induction ts with
  | nil => simp [marked, means]
  | cons t ts ih =>
    have ht : 0 ≤ 1 - t^2 := sub_nonneg.mpr (h t (by simp))
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
    have step := mul_nonneg ht (sq_nonneg (marked ts - t * means ts))
    rw [← norm_identity] at step
    exact le_trans (sub_nonneg.mp step) hh

theorem marked_le_one (ts : List K) (h : ∀ t ∈ ts, t^2 ≤ 1) :
    marked ts ≤ 1 := by
  linarith [norm_bound ts h, sq_nonneg (means ts), sq_nonneg (marked ts - 1)]

#print axioms norm_identity
#print axioms norm_bound
#print axioms marked_le_one
end Goodman.HookMatching
