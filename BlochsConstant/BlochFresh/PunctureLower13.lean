module

public import BlochFresh.CriticalSlit12

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Lower approximation to 2q log(1/q)/(1-q²), for 0<q<1.
    Four positive terms of the atanh series. -/
def punctureFactor13 (q : ℝ) : ℝ :=
  let u := (1-q)/(1+q)
  (1-u^2)*(1+u^2/3+u^4/5+u^6/7)

/-- Universal cover of the disk with finitely many punctures. Solynin's
    strong submultiplicativity, the explicit once-punctured disk metric,
    and the four-term atanh lower estimate give the derivative bound.
    See Kraus–Roth arXiv:1603.06818, Theorem 1.1 and RESEARCH13.md.
    Injectivity of T is neither asserted nor required. -/
axiom punctured_chart13 (R d : ℝ) (s : Finset ℂ)
    (hd : 0 < d) (hdR : d < R) (hR : R ≤ 1)
    (hs : ∀ z ∈ s, d ≤ ‖z‖ ∧ ‖z‖ < R) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T unitDisk ∧ T 0 = 0 ∧
      (∀ z ∈ unitDisk, deriv T z ≠ 0) ∧
      (∀ z ∈ unitDisk, ‖T z‖ < R ∧ T z ∉ s) ∧
      R*(punctureFactor13 (d/R))^s.card ≤ ‖deriv T 0‖

/-- Applies to arbitrary angular configurations of the critical set. -/
theorem puncture_lower13 {f : ℂ → ℂ} {R d r : ℝ} (s : Finset ℂ)
    (hf : Normalized f) (hd : 0 < d) (hdR : d < R) (hR : R ≤ 1)
    (hs : ∀ z ∈ s, d ≤ ‖z‖ ∧ ‖z‖ < R)
    (hcrit : ∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → z ∈ s)
    (hr : 0 < r) (hb : r < (51/100 : ℝ)*(R*(punctureFactor13 (d/R))^s.card)) : Schlicht f r := by
  obtain ⟨T,hT,hT0,hreg,hm,hscale⟩ := punctured_chart13 R d s hd hdR hR hs
  have hmap : MapsTo T unitDisk unitDisk := by
    intro z hz
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le (hm z hz).1 hR
  have hfr : ∀ z ∈ unitDisk, deriv f (T z) ≠ 0 := by
    intro z hz hz0
    exact (hm z hz).2 (hcrit _ (hm z hz).1 hz0)
  apply critical_free_chart12 hf hT hmap hT0 hreg hfr hr
  exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hscale (by norm_num))

/-- No set of at most two critical points can cover the critical points
    inside radius 0.98 for a candidate with radius cap 0.455. The finite
    set must consist of points in the annulus [0.577,0.98). -/
theorem two_punctures_excluded13 {f : ℂ → ℂ} (hf : Normalized f)
    (hc : RadiusCap f (455/1000)) (s : Finset ℂ) (hn : s.card ≤ 2)
    (hs : ∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 98/100) :
    ∃ z : ℂ, ‖z‖ < 98/100 ∧ deriv f z = 0 ∧ z ∉ s := by
  by_contra h
  have hcrit : ∀ z : ℂ, ‖z‖ < 98/100 → deriv f z = 0 → z ∈ s := by
    intro z hz hz0
    by_contra hne
    exact h ⟨z,hz,hz0,hne⟩
  have hn' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hb : (4555/10000 : ℝ) < (51/100 : ℝ)*((98/100 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(98/100)))^s.card) := by
    rcases hn' with he | he | he
    · rw [he]; norm_num
    · rw [he]; norm_num [punctureFactor13]
    · rw [he]; norm_num [punctureFactor13]
  have hS := puncture_lower13 s hf (d := 577/1000) (R := 98/100)
    (r := 4555/10000) (by norm_num) (by norm_num) (by norm_num) hs hcrit (by norm_num) hb
  have hbad := hc _ hS
  norm_num at hbad

/-- One puncture cannot cover the critical points inside radius 0.97
    for a candidate competitive with the known upper endpoint. -/
theorem one_puncture_excluded13 {f : ℂ → ℂ} (hf : Normalized f)
    (hc : RadiusCap f (4719/10000)) (s : Finset ℂ) (hn : s.card ≤ 1)
    (hs : ∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 97/100) :
    ∃ z : ℂ, ‖z‖ < 97/100 ∧ deriv f z = 0 ∧ z ∉ s := by
  by_contra h
  have hcrit : ∀ z : ℂ, ‖z‖ < 97/100 → deriv f z = 0 → z ∈ s := by
    intro z hz hz0
    by_contra hne
    exact h ⟨z,hz,hz0,hne⟩
  have hn' : s.card = 0 ∨ s.card = 1 := by omega
  have hb : (473/1000 : ℝ) < (51/100 : ℝ)*((97/100 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(97/100)))^s.card) := by
    rcases hn' with he | he
    · rw [he]; norm_num
    · rw [he]; norm_num [punctureFactor13]
  have hS := puncture_lower13 s hf (d := 577/1000) (R := 97/100)
    (r := 473/1000) (by norm_num) (by norm_num) (by norm_num) hs hcrit (by norm_num) hb
  have hbad := hc _ hS
  norm_num at hbad

#print axioms puncture_lower13
#print axioms two_punctures_excluded13
#print axioms one_puncture_excluded13
end BlochFresh
