module

public import BlochFresh.PunctureLower13

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- The pointwise Solynin product, with separate radial floors for two
    disjoint groups of punctures. See the derivation in RESEARCH14.md. -/
axiom weighted_puncture_chart14 (R d e : ℝ) (s t : Finset ℂ)
    (hd : 0 < d) (hde : d ≤ e) (heR : e < R) (hR : R ≤ 1)
    (hst : Disjoint s t)
    (hs : ∀ z ∈ s, d ≤ ‖z‖ ∧ ‖z‖ < R)
    (ht : ∀ z ∈ t, e ≤ ‖z‖ ∧ ‖z‖ < R) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T unitDisk ∧ T 0 = 0 ∧
      (∀ z ∈ unitDisk, deriv T z ≠ 0) ∧
      (∀ z ∈ unitDisk, ‖T z‖ < R ∧ T z ∉ s ∧ T z ∉ t) ∧
      R*(punctureFactor13 (d/R))^s.card*(punctureFactor13 (e/R))^t.card ≤ ‖deriv T 0‖

theorem weighted_puncture_lower14 {f : ℂ → ℂ} {R d e r : ℝ} (s t : Finset ℂ)
    (hf : Normalized f) (hd : 0 < d) (hde : d ≤ e) (heR : e < R) (hR : R ≤ 1)
    (hst : Disjoint s t)
    (hs : ∀ z ∈ s, d ≤ ‖z‖ ∧ ‖z‖ < R)
    (ht : ∀ z ∈ t, e ≤ ‖z‖ ∧ ‖z‖ < R)
    (hcrit : ∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → z ∈ s ∨ z ∈ t)
    (hr : 0 < r)
    (hb : r < (51/100 : ℝ)*(R*(punctureFactor13 (d/R))^s.card*(punctureFactor13 (e/R))^t.card)) : Schlicht f r := by
  obtain ⟨T,hT,hT0,hreg,hm,hscale⟩ := weighted_puncture_chart14 R d e s t hd hde heR hR hst hs ht
  have hmap : MapsTo T unitDisk unitDisk := by
    intro z hz
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le (hm z hz).1 hR
  have hfr : ∀ z ∈ unitDisk, deriv f (T z) ≠ 0 := by
    intro z hz hz0
    rcases hcrit _ (hm z hz).1 hz0 with hzS | hzT
    · exact (hm z hz).2.1 hzS
    · exact (hm z hz).2.2 hzT
  apply critical_free_chart12 hf hT hmap hT0 hreg hfr hr
  exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hscale (by norm_num))

/-- A three-point cover with at most two points near the origin and a
    third at modulus at least 0.8 cannot support a 0.455 radius cap. -/
theorem three_punctures_split14 {f : ℂ → ℂ} (s t : Finset ℂ)
    (hf : Normalized f) (hc : RadiusCap f (455/1000))
    (hns : s.card ≤ 2) (hnt : t.card ≤ 1) (hst : Disjoint s t)
    (hs : ∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 99/100)
    (ht : ∀ z ∈ t, (8/10 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 99/100) :
    ∃ z : ℂ, ‖z‖ < 99/100 ∧ deriv f z = 0 ∧ z ∉ s ∧ z ∉ t := by
  by_contra h
  have hcrit : ∀ z : ℂ, ‖z‖ < 99/100 → deriv f z = 0 → z ∈ s ∨ z ∈ t := by
    intro z hz hz0
    by_contra hne
    exact h ⟨z,hz,hz0,fun hzS => hne (Or.inl hzS),fun hzT => hne (Or.inr hzT)⟩
  have hns' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnt' : t.card = 0 ∨ t.card = 1 := by omega
  have hb : (4551/10000 : ℝ) < (51/100 : ℝ)*((99/100 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(99/100)))^s.card*
      (punctureFactor13 ((8/10 : ℝ)/(99/100)))^t.card) := by
    rcases hns' with hsa | hsa | hsa <;> rcases hnt' with hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  have hS := weighted_puncture_lower14 s t hf (d := 577/1000) (e := 8/10)
    (R := 99/100) (r := 4551/10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hst hs ht hcrit (by norm_num) hb
  have hbad := hc _ hS
  norm_num at hbad

/-- Even four punctures can be excluded if at most two are below 0.85. -/
theorem four_punctures_split14 {f : ℂ → ℂ} (s t : Finset ℂ)
    (hf : Normalized f) (hc : RadiusCap f (455/1000))
    (hns : s.card ≤ 2) (hnt : t.card ≤ 2) (hst : Disjoint s t)
    (hs : ∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 99/100)
    (ht : ∀ z ∈ t, (85/100 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 99/100) :
    ∃ z : ℂ, ‖z‖ < 99/100 ∧ deriv f z = 0 ∧ z ∉ s ∧ z ∉ t := by
  by_contra h
  have hcrit : ∀ z : ℂ, ‖z‖ < 99/100 → deriv f z = 0 → z ∈ s ∨ z ∈ t := by
    intro z hz hz0
    by_contra hne
    exact h ⟨z,hz,hz0,fun hzS => hne (Or.inl hzS),fun hzT => hne (Or.inr hzT)⟩
  have hns' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnt' : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  have hb : (45501/100000 : ℝ) < (51/100 : ℝ)*((99/100 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(99/100)))^s.card*
      (punctureFactor13 ((85/100 : ℝ)/(99/100)))^t.card) := by
    rcases hns' with hsa | hsa | hsa <;> rcases hnt' with hta | hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  have hS := weighted_puncture_lower14 s t hf (d := 577/1000) (e := 85/100)
    (R := 99/100) (r := 45501/100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hst hs ht hcrit (by norm_num) hb
  have hbad := hc _ hS
  norm_num at hbad

#print axioms weighted_puncture_lower14
#print axioms three_punctures_split14
#print axioms four_punctures_split14
end BlochFresh
