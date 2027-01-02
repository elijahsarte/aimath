module

public import Goodman.Global.PowerWeightScaling

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- A complete lower-valence coefficient sequence transfers to all indices
    of its power-sparse lift, not only the multiples of the power. -/
theorem scaled_sparse_goodman_all (m p : ℕ) (hm : 0 < m)
    (b c : ℕ → ℂ) (hc : ∀ j, c (m*j) = b j)
    (hs : ∀ j, ¬ m ∣ j → c j = 0)
    (hrow : ∀ n, p < n → ‖b n‖ ≤ bound p n b)
    (n : ℕ) (hn : m*p < n) : ‖c n‖ ≤ bound (m*p) n c := by
  by_cases hd : m ∣ n
  · obtain ⟨k,hk⟩ := hd
    have hpk : p < k := by
      by_contra h
      have hh := Nat.mul_le_mul_left m (le_of_not_gt h)
      rw [← hk] at hh
      omega
    rw [hk]
    exact scaled_goodman_row_transfer m p k hm hpk b c hc (hrow k hpk)
  · rw [hs n hd,norm_zero]
    unfold bound
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (d_nonneg _ _ _ (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _)

/-- Analytic power lifts reduce to the exact lower valence budget; the
    lower-valence coefficient theorem is an explicit premise. -/
theorem analytic_power_sparse_goodman (m p : ℕ) (hm : 0 < m)
    (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g disk)
    (hv : AtMostValent (m*p) (fun z => g (z^m)))
    (b c : ℕ → ℂ) (hc : ∀ j, c (m*j) = b j)
    (hs : ∀ j, ¬ m ∣ j → c j = 0)
    (hrow : AtMostValent p g → ∀ n, p < n → ‖b n‖ ≤ bound p n b)
    (n : ℕ) (hn : m*p < n) : ‖c n‖ ≤ bound (m*p) n c := by
  have hpg : AtMostValent p g := by
    apply analytic_power_precomp_valence_descent hm _ hg hv
    rw [Nat.add_mul,one_mul]
    have he : p*m = m*p := Nat.mul_comm p m
    omega
  exact scaled_sparse_goodman_all m p hm b c hc hs (hrow hpg) n hn

end Goodman
end
end
