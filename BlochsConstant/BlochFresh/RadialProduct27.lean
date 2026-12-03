module

public import BlochFresh.CriticalScales26

@[expose] public section
open Set
open scoped BigOperators
noncomputable section
namespace BlochFresh

/-- Solynin's finite intersection inequality, applied to a disk with
    individually removed punctures; each radius contributes its own factor.
    Kraus–Roth arXiv:1603.06818, Theorem 1.1 and Remark 1.3. -/
axiom radial_product_chart27 (R : ℝ) (s : Finset ℂ)
    (hR0 : 0 < R) (hR : R ≤ 1)
    (hs : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < R) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T unitDisk ∧ T 0 = 0 ∧
      (∀ z ∈ unitDisk, deriv T z ≠ 0) ∧
      (∀ z ∈ unitDisk, ‖T z‖ < R ∧ T z ∉ s) ∧
      R*(∏ z ∈ s, punctureFactor13 (‖z‖/R)) ≤ ‖deriv T 0‖

/-- No binning or uniform lower radial floor is needed. -/
theorem radial_product_lower27 {f : ℂ → ℂ} {R r : ℝ} (s : Finset ℂ)
    (hf : Normalized f) (hR0 : 0 < R) (hR : R ≤ 1)
    (hs : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < R)
    (hcrit : ∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → z ∈ s)
    (hr : 0 < r)
    (hb : r < (51/100 : ℝ)*(R*(∏ z ∈ s, punctureFactor13 (‖z‖/R)))) : Schlicht f r := by
  obtain ⟨T,hT,hT0,hreg,hm,hscale⟩ := radial_product_chart27 R s hR0 hR hs
  have hmap : MapsTo T unitDisk unitDisk := by
    intro z hz
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le (hm z hz).1 hR
  have hfr : ∀ z ∈ unitDisk, deriv f (T z) ≠ 0 := by
    intro z hz hz0
    exact (hm z hz).2 (hcrit _ (hm z hz).1 hz0)
  apply critical_free_chart12 hf hT hmap hT0 hreg hfr hr
  exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hscale (by norm_num))

def radialProductRegion27 (f : ℂ → ℂ) : Prop :=
  ∃ (R : ℝ) (s : Finset ℂ), 0 < R ∧ R ≤ 1 ∧
    (∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < R) ∧
    (∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → z ∈ s) ∧
    (448503/1000000 : ℝ) < (51/100 : ℝ)*(R*(∏ z ∈ s, punctureFactor13 (‖z‖/R)))

theorem radial_product_disk27 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : radialProductRegion27 f) : Schlicht f (448503/1000000) := by
  obtain ⟨R,s,hR0,hR,hs,hcrit,hb⟩ := hp
  exact radial_product_lower27 s hf hR0 hR hs hcrit (by norm_num) hb

/-- Six unequal radii can satisfy the product test; no assertion that a
    normalized function has this critical configuration is made. -/
theorem six_radial_factors27 : (4612/10000 : ℝ) <
    (51/100 : ℝ)*(999/1000)*
      punctureFactor13 ((577/1000 : ℝ)/(999/1000))*
      punctureFactor13 ((650/1000 : ℝ)/(999/1000))*
      punctureFactor13 ((760/1000 : ℝ)/(999/1000))*
      punctureFactor13 ((850/1000 : ℝ)/(999/1000))*
      punctureFactor13 ((900/1000 : ℝ)/(999/1000))*
      punctureFactor13 ((940/1000 : ℝ)/(999/1000)) := by
  norm_num [punctureFactor13]

#print axioms six_radial_factors27
#print axioms radial_product_lower27
#print axioms radial_product_disk27
end BlochFresh
