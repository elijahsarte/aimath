module

public import Goodman.Core

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- A row of an exact coefficient transfer operator. -/
def Transfer (p : ℕ) (e : ℕ → ℂ) (b : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range p, e (j+1) * b (j+1)

/-- The triangle inequality step in Lyzzaik–Styer works at arbitrary order. -/
theorem transfer_bound (p n : ℕ) (e b : ℕ → ℂ)
    (he : ∀ j ∈ Finset.range p, ‖e (j+1)‖ ≤ D p (j+1) n) :
    ‖Transfer p e b‖ ≤ bound p n b := by
  unfold Transfer bound
  calc
    ‖∑ j ∈ Finset.range p, e (j+1)*b (j+1)‖ ≤
        ∑ j ∈ Finset.range p, ‖e (j+1)*b (j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range p, D p (j+1) n * ‖b (j+1)‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (he j hj) (norm_nonneg _)

/-- Arbitrary initial coefficients force every entrywise estimate; the abstract
    transfer criterion is an equivalence, not only a sufficient condition. -/
theorem transfer_criterion (p n : ℕ) (e : ℕ → ℂ) :
    (∀ j ∈ Finset.range p, ‖e (j+1)‖ ≤ D p (j+1) n) ↔
    (∀ b : ℕ → ℂ, ‖Transfer p e b‖ ≤ bound p n b) := by
  constructor
  · intro h b
    exact transfer_bound p n e b h
  · intro h j hj
    classical
    let b : ℕ → ℂ := fun k => if k = j+1 then 1 else 0
    have hb := h b
    have ht : Transfer p e b = e (j+1) := by
      unfold Transfer
      rw [Finset.sum_eq_single j]
      · simp [b]
      · intro i _ hij
        simp [b, hij]
      · exact fun hnot => (hnot hj).elim
    have hr : bound p n b = D p (j+1) n := by
      unfold bound
      rw [Finset.sum_eq_single j]
      · simp [b]
      · intro i _ hij
        simp [b, hij]
      · exact fun hnot => (hnot hj).elim
    rwa [ht, hr] at hb

end Goodman

end
end
