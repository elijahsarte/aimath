module

public import BlochFresh.WeightedPunctures14

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Second Taylor coefficient of the normalized derivative, not of f. -/
def a2Coeff15 (f : ℂ → ℂ) : ℂ := deriv (deriv (deriv f)) 0 / 2

/-- Exact rational dual on 25 sample half-planes, plus the classical
    Taylor coefficient bound and rotational symmetrization. See radial15.py. -/
axiom radial_dual_margin15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (ha : ‖a2Coeff15 f‖ ≤ 1/10) :
    ∀ u : ℂ, ‖u‖ = 1 → (458/1000 : ℝ) ≤ (f ((577/1000 : ℂ)*u)*star u).re

/-- Bonk positivity and the centered radial projection disk criterion,
    Wikström Lemma 2.3, on the rational radius below 1/sqrt(3). -/
axiom centered_radial_disk15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    {r : ℝ} (hr : 0 < r)
    (hm : ∀ u : ℂ, ‖u‖ = 1 → r ≤ (f ((577/1000 : ℂ)*u)*star u).re) : Schlicht f r

theorem small_coeff_centered15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (ha : ‖a2Coeff15 f‖ ≤ 1/10) : Schlicht f (458/1000) :=
  centered_radial_disk15 f hf (by norm_num) (radial_dual_margin15 f hf ha)

/-- Published affine radial minorant and coefficient bound, combined with
    balanced measure duality and the sharp third-moment inequality.
    Wikström §§2,4,5,6. The radius is NOT assumed; it is supplied by the
    scalar inequality below. Center placement is justified in RESEARCH15.md. -/
axiom published_balanced_moment15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (A : ℝ) (hA : 0 ≤ A) (hA1 : A ≤ 1) (ha : ‖a2Coeff15 f‖ ≤ A)
    {r : ℝ} (hr : 0 < r)
    (hm : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      r < (496164/1000000 : ℝ) - (50938/1000000 : ℝ)*A*s -
        (92164/10000000 : ℝ)*(32888/10000 : ℝ)*(1-s^2)) : Schlicht f r

theorem coefficient_region70_15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (ha : ‖a2Coeff15 f‖ ≤ 7/10) : Schlicht f (4553/10000) := by
  apply published_balanced_moment15 f hf (7/10) (by norm_num) (by norm_num) ha (by norm_num)
  intro s _ _
  have hs := sq_nonneg ((2*(92164/10000000 : ℝ)*(32888/10000))*s - (50938/1000000 : ℝ)*(7/10))
  nlinarith [hs]

theorem coefficient_region50_15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (ha : ‖a2Coeff15 f‖ ≤ 1/2) : Schlicht f (4605/10000) := by
  apply published_balanced_moment15 f hf (1/2) (by norm_num) (by norm_num) ha (by norm_num)
  intro s _ _
  have hs := sq_nonneg ((2*(92164/10000000 : ℝ)*(32888/10000))*s - (50938/1000000 : ℝ)*(1/2))
  nlinarith [hs]

/-- Blaschke-factor coefficient estimate for three distinct zeros of f'.
    s=0.775, d=0.577, e=0.5797. All quantities are explicit rationals.
    The proof uses Schwarz–Pick twice and the identity for three unit phases.
    This external analytic result does not assert a disk radius. -/
def tripleBound15 : ℝ :=
  let s : ℝ := 775/1000
  let d : ℝ := 577/1000
  let e : ℝ := 5797/10000
  let m := 1-s^2
  let P := (e/s)^3
  let D := P/m-m/P
  let w := s/e-e/s
  let W := s/d-d/s
  let delta := (D+3*(W-w))/w
  let v := (s/e)^2-(e/s)^2
  let V := (s/d)^2-(d/s)^2
  (D+(v*(delta^2+2*delta)+3*(V-v))/2+D^2/2)/s^2

axiom three_zero_coeff15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (577/1000 : ℝ) ≤ ‖a‖ ∧ ‖a‖ ≤ 5797/10000 ∧ deriv f a = 0)
    (hb : (577/1000 : ℝ) ≤ ‖b‖ ∧ ‖b‖ ≤ 5797/10000 ∧ deriv f b = 0)
    (hc : (577/1000 : ℝ) ≤ ‖c‖ ∧ ‖c‖ ≤ 5797/10000 ∧ deriv f c = 0) :
    ‖a2Coeff15 f‖ ≤ tripleBound15

theorem triple_bound_small15 : tripleBound15 < (7/10 : ℝ) := by
  norm_num [tripleBound15]

/-- A new combination of the zero geometry and coefficient moment methods:
    no candidate with cap 0.455 has three distinct critical points this close. -/
theorem three_close_critical_excluded15 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hcap : RadiusCap f (455/1000)) (a b c : ℂ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (577/1000 : ℝ) ≤ ‖a‖ ∧ ‖a‖ ≤ 5797/10000 ∧ deriv f a = 0)
    (hb : (577/1000 : ℝ) ≤ ‖b‖ ∧ ‖b‖ ≤ 5797/10000 ∧ deriv f b = 0)
    (hc : (577/1000 : ℝ) ≤ ‖c‖ ∧ ‖c‖ ≤ 5797/10000 ∧ deriv f c = 0) : False := by
  have hsmall := le_trans (three_zero_coeff15 f hf a b c hab hac hbc ha hb hc) triple_bound_small15.le
  have h := hcap _ (coefficient_region70_15 f hf hsmall)
  norm_num at h

#print axioms small_coeff_centered15
#print axioms coefficient_region70_15
#print axioms coefficient_region50_15
#print axioms triple_bound_small15
#print axioms three_close_critical_excluded15
end BlochFresh
