module

public import BlochFresh.Baseline

@[expose] public section
open scoped BigOperators

namespace BlochFresh

/-- Wikström §7, near-branch moment bound.  s=|ν₂|.  The bound on |ν₃|
    has already been used to obtain k(1-s²), k=η|α₃|. -/
theorem moment_minimum {a p k s : ℝ} (_hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hk : 0 ≤ k) (hp : 2*k ≤ p) :
    a-p ≤ a-p*s-k*(1-s^2) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ p-k*(1+s) by
    have h2 := mul_le_mul_of_nonneg_left hs1 hk
    nlinarith)
  nlinarith

/-- Exact rational gain available from the near branch (17); not global. -/
theorem near_gain {a p k s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hk : 0 ≤ k) (hp : 2*k ≤ p)
    (h : Real.sqrt 3/4 + 15304/1000000 ≤ a-p) :
    Real.sqrt 3/4 + 15304/1000000 ≤ a-p*s-k*(1-s^2) :=
  le_trans h (moment_minimum hs hs1 hk hp)

/-- Generic exact LP dual certificate, with signed residuals and nonnegative
    weights.  Applies to a finite collection of verified support inequalities.
    The analytic tail must be bounded separately. -/
theorem dual_certificate {n : ℕ} (w v c : Fin n → ℝ) (T R : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≤ c i)
    (hR : R ≤ ∑ i, w i * v i + T) :
    R ≤ (∑ i, w i*c i) + T := by
  apply le_trans hR
  exact add_le_add_left (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hw i))) T

/-- A lower-bound case split cannot export the better branch alone. -/
theorem combine_branches (P : (ℂ → ℂ) → Prop) (lNear lAway : ℝ)
    (hN : ∀ f, Normalized f → P f → ∀ r, 0 < r → r < lNear → Schlicht f r)
    (hA : ∀ f, Normalized f → ¬ P f → ∀ r, 0 < r → r < lAway → Schlicht f r) :
    Guaranteed (min lNear lAway) := by
  classical
  intro f hf r hr hlt
  by_cases h : P f
  · exact hN f hf h r hr (lt_of_lt_of_le hlt (min_le_left _ _))
  · exact hA f hf h r hr (lt_of_lt_of_le hlt (min_le_right _ _))

/-- Adaptive cover lemma: a finite set of strictly positive rational margins
    has a uniform positive margin.  No assumption about a sampled midpoint. -/
theorem finite_margin {ι : Type*} (S : Finset ι) (m : ι → ℝ)
    (hm : ∀ i ∈ S, 0 < m i) : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ S, e ≤ m i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨e, he, heS⟩ := ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
    have hma := hm a (Finset.mem_insert_self a S)
    refine ⟨min e (m a), lt_min he hma, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (heS i hi)

/-- Promotion is possible only when the actual away certificate has also
    been strengthened. No fixed-radius regional result is promoted. -/
theorem lower_promotion {eN eA : ℝ} (hN : 0 < eN) (hA : 0 < eA)
    (P : (ℂ → ℂ) → Prop)
    (near : ∀ f, Normalized f → P f → ∀ r, 0 < r → r < Wik+eN → Schlicht f r)
    (away : ∀ f, Normalized f → ¬P f → ∀ r, 0 < r → r < Wik+eA → Schlicht f r) :
    ∃ e : ℝ, 0 < e ∧ Guaranteed (Wik+e) := by
  refine ⟨min eN eA, lt_min hN hA, ?_⟩
  apply guaranteed_mono (combine_branches P (Wik+eN) (Wik+eA) near away)
  exact le_min (add_le_add_right (min_le_left _ _) _) (add_le_add_right (min_le_right _ _) _)

end BlochFresh
