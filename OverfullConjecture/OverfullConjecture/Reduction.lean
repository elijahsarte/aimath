module

public import OverfullConjecture.Soundness
public import OverfullConjecture.Critical

@[expose] public section

namespace OverfullConjecture

/-- A finite range and a large-order range jointly imply the unrestricted converse. -/
theorem combine_ranges (N : ℕ) (hsmall : FiniteConverse N)
    (hlarge : ∀ n ≥ N, ConverseAt n) : ∀ n, ConverseAt n := by
  intro n
  by_cases hn : n < N
  · exact hsmall n hn
  · exact hlarge n (Nat.le_of_not_gt hn)

/-- The gap cannot be closed by a finite search unless its upper limit covers the cutoff. -/
theorem combine_asymptotic (hasym : AsymptoticConverse)
    (hfinite : ∀ N, (∀ n ≥ N, ConverseAt n) → FiniteConverse N) :
    ∀ n, ConverseAt n := by
  obtain ⟨N, hN⟩ := hasym
  exact combine_ranges N (hfinite N hN) hN

/-- The original threshold implies the stronger asymptotic threshold numerically. -/
theorem threshold_bridge (n d : ℕ) (h : n < 3 * d) :
    2 * ((n - 1) / 8) ≤ d := by omega

/-- Explicit interface for the ordinary coloring-implies-no-overfull implication. -/
def Soundness : Prop := ∀ (n k : ℕ) (G : Graph n),
  Colorable G k → ¬ HasOverfull G k

theorem finish (hsound : Soundness) (hconv : ∀ n, ConverseAt n) : Conjecture := by
  intro n G hn
  exact ⟨hsound n (delta G) G, hconv n G hn⟩

theorem finish_converse (hconv : ∀ n, ConverseAt n) : Conjecture := by
  apply finish _ hconv
  intro n k G hc
  exact coloring_no_overfull G hc

/-- Source-paper statement interfaces; none is asserted as a theorem in R01. -/
def SharpLargeOrder : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ G : Graph n,
  2 * ((n - 1) / 8) ≤ delta G →
  (Colorable G (delta G) ↔ ¬ HasOverfull G (delta G))

theorem sharp_to_asymptotic (h : SharpLargeOrder) : AsymptoticConverse := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro n hn G hd hno
  exact (hN n hn G (threshold_bridge n (delta G) hd)).mpr hno

end OverfullConjecture
