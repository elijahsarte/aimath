module

public import Goodman.Algebra.Transfer

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- Direct target for the unrestricted valence class: a bounded transfer row.
    This does not assume polynomial composition or density of such functions. -/
def GlobalTransfer : Prop :=
  ∀ (p n : ℕ) (f : ℂ → ℂ) (b : ℕ → ℂ),
    0 < p → p < n → AnalyticOnNhd ℂ f disk → AtMostValent p f → Represents f b →
    ∃ e : ℕ → ℂ, b n = Transfer p e b ∧
      ∀ j ∈ Finset.range p, ‖e (j+1)‖ ≤ D p (j+1) n

theorem conjecture_of_global_transfer (h : GlobalTransfer) : Conjecture := by
  intro p n f b hp hn ha hv hb
  obtain ⟨e, he, hE⟩ := h p n f b hp hn ha hv hb
  rw [he]
  exact transfer_bound p n e b hE

/-- Separate open local-to-global bridge: no assumption that polynomial
    compositions exhaust all p-valent functions is hidden in the main target. -/
def FirstNontrivial : Prop :=
  ∀ (f : ℂ → ℂ) (b : ℕ → ℂ), AnalyticOnNhd ℂ f disk →
    AtMostValent 2 f → Represents f b → ‖b 3‖ ≤ 5*‖b 1‖+4*‖b 2‖

theorem conjecture_implies_first (h : Conjecture) : FirstNontrivial := by
  intro f b ha hv hb
  have ht := h 2 3 f b (by decide) (by decide) ha hv hb
  norm_num [bound, D, Finset.sum_range_succ, Nat.factorial] at ht
  linarith

end Goodman

end
end
