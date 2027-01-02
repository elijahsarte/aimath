module

public import Mathlib

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- The full open unit disk. -/
def disk : Set ℂ := {z | ‖z‖ < 1}

/-- At most p distinct preimages of each value, with no normalization on b₁. -/
def AtMostValent (p : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ (w : ℂ) (z : Fin (p + 1) → ℂ),
    (∀ i, z i ∈ disk) → (∀ i, f (z i) = w) → ¬ Function.Injective z

/-- The series is tied to the actual function on the whole disk. -/
def Represents (f : ℂ → ℂ) (b : ℕ → ℂ) : Prop :=
  b 0 = 0 ∧ ∀ z ∈ disk, HasSum (fun j : ℕ => b j * z ^ j) (f z)

/-- The factorial formula is intended for 1 ≤ k ≤ p < n. -/
def D (p k n : ℕ) : ℝ :=
  (2 * (k : ℝ) * ((n+p).factorial : ℝ)) /
    (((p+k).factorial : ℝ) * ((p-k).factorial : ℝ) *
     ((n-p-1).factorial : ℝ) * ((n : ℝ)^2 - (k : ℝ)^2))

def bound (p n : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range p, D p (j+1) n * ‖b (j+1)‖

/-- The unrestricted 1948 problem, a proposition rather than an assumed theorem. -/
def Conjecture : Prop :=
  ∀ (p n : ℕ) (f : ℂ → ℂ) (b : ℕ → ℂ),
    0 < p → p < n → AnalyticOnNhd ℂ f disk → AtMostValent p f →
    Represents f b → ‖b n‖ ≤ bound p n b

theorem atMostValent_one_of_injOn {f : ℂ → ℂ}
    (h : Set.InjOn f disk) : AtMostValent 1 f := by
  intro w z hz hw hi
  have he : z 0 = z 1 := h (hz 0) (hz 1) ((hw 0).trans (hw 1).symm)
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne (hi he)

theorem d_nonneg (p k n : ℕ) (hk : k ≤ p) (hn : p < n) : 0 ≤ D p k n := by
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hk (Nat.le_of_lt hn))
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hs : 0 ≤ (n : ℝ)^2 - (k : ℝ)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hkn) (add_nonneg hn0 hk0)
    nlinarith only [hm]
  unfold D
  exact div_nonneg (by positivity) (mul_nonneg (by positivity) hs)

end Goodman

end
end
