module

public import Goodman.Global.RadialReduction

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- A finite polynomial series that is genuinely p-valent in the disk.
    The analytic condition is retained to match the original conjecture. -/
def FiniteSeriesConjecture : Prop :=
  ∀ (p n : ℕ) (f : ℂ → ℂ) (b : ℕ → ℂ) (N : ℕ),
    0 < p → p < n → AnalyticOnNhd ℂ f disk → AtMostValent p f →
    Represents f b → (∀ j, N < j → b j = 0) → ‖b n‖ ≤ bound p n b

/-- The missing analytic approximation theorem. Unlike coefficientwise
    approximation alone, this requires preservation of the full valence
    restriction, as well as the exact Taylor jet through the requested n. -/
def FiniteJetBridge : Prop :=
  ∀ (p n : ℕ) (f : ℂ → ℂ) (b : ℕ → ℂ) (R : ℝ),
    0 < p → p < n → 1 < R →
    AnalyticOnNhd ℂ f {z | ‖z‖ < R} → AtMostValentRadius p R f → Represents f b →
    ∃ (g : ℂ → ℂ) (c : ℕ → ℂ) (N : ℕ),
      AnalyticOnNhd ℂ g disk ∧ AtMostValent p g ∧ Represents g c ∧
      (∀ j, N < j → c j = 0) ∧ (∀ j, j ≤ n → c j = b j)

/-- The Goodman functional is determined by a finite Taylor jet. -/
theorem bound_eq_of_jet {p n : ℕ} {b c : ℕ → ℂ} (hn : p < n)
    (h : ∀ j, j ≤ n → c j = b j) : bound p n c = bound p n b := by
  unfold bound
  apply Finset.sum_congr rfl
  intro j hj
  rw [h (j+1) (by have hlt := Finset.mem_range.mp hj; omega)]

/-- A precise reduction to polynomial series, conditional only on the
    separately displayed valence-preserving finite-jet bridge. -/
theorem conjecture_of_finite_series (hfinite : FiniteSeriesConjecture)
    (hjet : FiniteJetBridge) : Conjecture := by
  apply conjecture_of_extended
  intro p n f b R hp hn hR ha hv hb
  obtain ⟨g, c, N, hg, hvg, hcg, htail, hmatch⟩ :=
    hjet p n f b R hp hn hR ha hv hb
  have h := hfinite p n g c N hp hn hg hvg hcg htail
  rw [hmatch n le_rfl, bound_eq_of_jet hn hmatch] at h
  exact h

theorem finite_series_of_conjecture (h : Conjecture) : FiniteSeriesConjecture := by
  intro p n f b _ hp hn ha hv hb _
  exact h p n f b hp hn ha hv hb

theorem finite_series_iff_conjecture (hjet : FiniteJetBridge) :
    FiniteSeriesConjecture ↔ Conjecture :=
  ⟨fun h => conjecture_of_finite_series h hjet, finite_series_of_conjecture⟩

end Goodman
end
end
