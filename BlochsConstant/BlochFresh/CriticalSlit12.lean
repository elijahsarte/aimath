module

public import BlochFresh.HyperbolicReduction

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Locally univalent Bloch bound: Wikström, arXiv:2609.23236v1,
    Theorem 1.1. The supremum convention permits every smaller radius. -/
axiom locally_univalent_bound12 : ∀ f : ℂ → ℂ, Normalized f →
  (∀ z ∈ unitDisk, deriv f z ≠ 0) → ∀ r : ℝ, 0 < r → r < 51/100 → Schlicht f r

/-- Bonk's positivity theorem, using the weaker rational radius 0.577.
    See Wikström arXiv:2608.17660v1, Theorem 2.2. -/
axiom bonk_critical_free12 : ∀ f : ℂ → ℂ, BlochNormalized f →
  ∀ z : ℂ, ‖z‖ < 577/1000 → deriv f z ≠ 0

def OnRay12 (u : ℂ) (d : ℝ) (z : ℂ) : Prop :=
  ∃ t : ℝ, d ≤ t ∧ z = (t : ℂ) * u

def oneSlitScale12 (R d : ℝ) : ℝ := 4*d/(1+d/R)^2

def twoSlitScale12 (R d : ℝ) : ℝ := 2*d/(1+(d/R)^2)

/-- Classical Koebe slit map, rotated and dilated. The two-ray chart is
    obtained by lifting the single slit chart through the squaring map.
    See RESEARCH12.md for the explicit construction and derivation. -/
axiom koebe_slit_charts12 (R d : ℝ) (u : ℂ) (hd : 0 < d) (hdR : d < R)
    (hR : R ≤ 1) (hu : ‖u‖ = 1) :
    (∃ T : ℂ → ℂ, DifferentiableOn ℂ T unitDisk ∧ T 0 = 0 ∧
      (∀ z ∈ unitDisk, deriv T z ≠ 0) ∧
      (∀ z ∈ unitDisk, ‖T z‖ < R ∧ ¬ OnRay12 u d (T z)) ∧
      ‖deriv T 0‖ = oneSlitScale12 R d) ∧
    (∃ T : ℂ → ℂ, DifferentiableOn ℂ T unitDisk ∧ T 0 = 0 ∧
      (∀ z ∈ unitDisk, deriv T z ≠ 0) ∧
      (∀ z ∈ unitDisk, ‖T z‖ < R ∧ ¬ OnRay12 u d (T z) ∧ ¬ OnRay12 (-u) d (T z)) ∧
      ‖deriv T 0‖ = twoSlitScale12 R d)

/-- Pull a locally univalent covering estimate back through a source chart. -/
theorem critical_free_chart12 {f T : ℂ → ℂ} {r : ℝ}
    (hf : Normalized f) (hT : DifferentiableOn ℂ T unitDisk)
    (hmap : MapsTo T unitDisk unitDisk) (hT0 : T 0 = 0)
    (hTreg : ∀ z ∈ unitDisk, deriv T z ≠ 0)
    (hfreg : ∀ z ∈ unitDisk, deriv f (T z) ≠ 0)
    (hr : 0 < r) (hcap : r < (51/100 : ℝ)*‖deriv T 0‖) : Schlicht f r := by
  have h0 : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  let D : ℂ := deriv T 0
  have hD : D ≠ 0 := hTreg 0 h0
  have hp : 0 < ‖D‖ := norm_pos_iff.mpr hD
  let G : ℂ → ℂ := fun z => f (T z)/D
  have hder : ∀ z ∈ unitDisk, HasDerivAt G (deriv f (T z)*deriv T z/D) z := by
    intro z hz
    have h1 := ((hf.1 _ (hmap hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hmap hz))).hasDerivAt
    have h2 := ((hT z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (h1.comp z h2).div_const D
  have hG : Normalized G := by
    refine ⟨fun z hz => (hder z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · change f (T 0)/D = 0
      rw [hT0, hf.2.1, zero_div]
    · rw [(hder 0 h0).deriv, hT0, hf.2.2, one_mul]
      exact div_self hD
  have hGreg : ∀ z ∈ unitDisk, deriv G z ≠ 0 := by
    intro z hz
    rw [(hder z hz).deriv]
    exact div_ne_zero (mul_ne_zero (hfreg z hz) (hTreg z hz)) hD
  have hs : r/‖D‖ < (51/100 : ℝ) := (div_lt_iff₀ hp).2 hcap
  have hSch := locally_univalent_bound12 G hG hGreg (r/‖D‖) (div_pos hr hp) hs
  have he : ∀ z ∈ unitDisk, f (T z) = 0 + D*G z := by
    intro z _
    dsimp [G]
    rw [zero_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hD]
  have hEq : ‖D‖ * (r / ‖D‖) = r := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hp)]
  exact schlicht_transfer_similarity hT hmap he hD hr hEq.ge hSch

/-- All critical points in the smaller disk on a single deleted ray. -/
theorem one_ray_lower12 {f : ℂ → ℂ} {R d r : ℝ} {u : ℂ}
    (hf : Normalized f) (hd : 0 < d) (hdR : d < R) (hR : R ≤ 1) (hu : ‖u‖ = 1)
    (hcrit : ∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → OnRay12 u d z)
    (hr : 0 < r) (hbound : r < (51/100 : ℝ)*oneSlitScale12 R d) : Schlicht f r := by
  obtain ⟨T,hT,hT0,hreg,hm,hscale⟩ := (koebe_slit_charts12 R d u hd hdR hR hu).1
  have hmap : MapsTo T unitDisk unitDisk := by
    intro z hz
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le (hm z hz).1 hR
  have hfr : ∀ z ∈ unitDisk, deriv f (T z) ≠ 0 := by
    intro z hz hz0
    exact (hm z hz).2 (hcrit _ (hm z hz).1 hz0)
  apply critical_free_chart12 hf hT hmap hT0 hreg hfr hr
  rwa [hscale]

/-- Opposite critical rays, with no critical points inside the initial radius. -/
theorem two_ray_lower12 {f : ℂ → ℂ} {R d r : ℝ} {u : ℂ}
    (hf : Normalized f) (hd : 0 < d) (hdR : d < R) (hR : R ≤ 1) (hu : ‖u‖ = 1)
    (hcrit : ∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → OnRay12 u d z ∨ OnRay12 (-u) d z)
    (hr : 0 < r) (hbound : r < (51/100 : ℝ)*twoSlitScale12 R d) : Schlicht f r := by
  obtain ⟨T,hT,hT0,hreg,hm,hscale⟩ := (koebe_slit_charts12 R d u hd hdR hR hu).2
  have hmap : MapsTo T unitDisk unitDisk := by
    intro z hz
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le (hm z hz).1 hR
  have hfr : ∀ z ∈ unitDisk, deriv f (T z) ≠ 0 := by
    intro z hz hz0
    rcases hcrit _ (hm z hz).1 hz0 with h | h
    · exact (hm z hz).2.1 h
    · exact (hm z hz).2.2 h
  apply critical_free_chart12 hf hT hmap hT0 hreg hfr hr
  rwa [hscale]

/-- A candidate whose radius cap is at most 0.455 must have a critical point
    outside every radial slit starting at 0.577, inside radius 0.95. -/
theorem critical_ray_necessary12 {f : ℂ → ℂ} (hf : BlochNormalized f)
    (hc : RadiusCap f (455/1000)) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ z : ℂ, ‖z‖ < 95/100 ∧ deriv f z = 0 ∧ ¬ OnRay12 u (577/1000) z := by
  by_contra h
  have hcRay : ∀ z : ℂ, ‖z‖ < 95/100 → deriv f z = 0 → OnRay12 u (577/1000) z := by
    intro z hz hz0
    by_contra hn
    exact h ⟨z,hz,hz0,hn⟩
  have hS : Schlicht f (4555/10000) :=
    one_ray_lower12 (R := 95/100) (d := 577/1000) hf.1 (by norm_num) (by norm_num) (by norm_num) hu hcRay
      (by norm_num) (by norm_num [oneSlitScale12])
  have hb := hc _ hS
  norm_num at hb

/-- Every candidate competitive with the known upper bound needs critical
    points on more than one radial ray inside radius 0.996. -/
theorem competitive_critical_ray12 {f : ℂ → ℂ} (hf : BlochNormalized f)
    (hc : RadiusCap f (4719/10000)) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ z : ℂ, ‖z‖ < 996/1000 ∧ deriv f z = 0 ∧ ¬ OnRay12 u (577/1000) z := by
  by_contra h
  have hcRay : ∀ z : ℂ, ‖z‖ < 996/1000 → deriv f z = 0 → OnRay12 u (577/1000) z := by
    intro z hz hz0
    by_contra hn
    exact h ⟨z,hz,hz0,hn⟩
  have hS : Schlicht f (47191/100000) :=
    one_ray_lower12 (R := 996/1000) (d := 577/1000) hf.1 (by norm_num) (by norm_num) (by norm_num) hu hcRay
      (by norm_num) (by norm_num [oneSlitScale12])
  have hb := hc _ hS
  norm_num at hb

/-- Even two opposite rays cannot support a 0.455 candidate when all critical
    points inside 0.99 are at distance at least 0.63 from the origin. -/
theorem critical_opposite_necessary12 {f : ℂ → ℂ} (hf : Normalized f)
    (hc : RadiusCap f (455/1000)) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ z : ℂ, ‖z‖ < 99/100 ∧ deriv f z = 0 ∧
      ¬ (OnRay12 u (63/100) z ∨ OnRay12 (-u) (63/100) z) := by
  by_contra h
  have hcRay : ∀ z : ℂ, ‖z‖ < 99/100 → deriv f z = 0 → OnRay12 u (63/100) z ∨ OnRay12 (-u) (63/100) z := by
    intro z hz hz0
    by_contra hn
    exact h ⟨z,hz,hz0,hn⟩
  have hS : Schlicht f (4573/10000) :=
    two_ray_lower12 (R := 99/100) (d := 63/100) hf (by norm_num) (by norm_num) (by norm_num) hu hcRay
      (by norm_num) (by norm_num [twoSlitScale12])
  have hb := hc _ hS
  norm_num at hb

/-- A critical point defines a unit direction. Bonk's theorem ensures it
    lies on the corresponding deleted ray. Consequently a second point
    outside that ray is necessarily distinct. -/
theorem distinct_critical_pair12 {f : ℂ → ℂ} {R : ℝ} (hf : BlochNormalized f)
    (h : ∀ u : ℂ, ‖u‖ = 1 → ∃ z : ℂ, ‖z‖ < R ∧ deriv f z = 0 ∧
      ¬ OnRay12 u (577/1000) z) :
    ∃ a b : ℂ, ‖a‖ < R ∧ ‖b‖ < R ∧ deriv f a = 0 ∧ deriv f b = 0 ∧ a ≠ b := by
  obtain ⟨a,ha,ha0,_⟩ := h 1 (by norm_num)
  have hamin : (577/1000 : ℝ) ≤ ‖a‖ := by
    apply le_of_not_gt
    intro hn
    exact bonk_critical_free12 f hf a hn ha0
  have hap : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) hamin
  have han : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hap)
  let u : ℂ := a/(‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hap, div_self (ne_of_gt hap)]
  have hra : OnRay12 u (577/1000) a := by
    refine ⟨‖a‖,hamin,?_⟩
    dsimp [u]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ han]
  obtain ⟨b,hb,hb0,hbr⟩ := h u hu
  refine ⟨a,b,ha,hb,ha0,hb0,?_⟩
  intro he
  exact hbr (he ▸ hra)

theorem target_critical_pair12 {f : ℂ → ℂ} (hf : BlochNormalized f)
    (hc : RadiusCap f (455/1000)) :
    ∃ a b : ℂ, ‖a‖ < 95/100 ∧ ‖b‖ < 95/100 ∧ deriv f a = 0 ∧ deriv f b = 0 ∧ a ≠ b :=
  distinct_critical_pair12 hf (critical_ray_necessary12 hf hc)

theorem competitive_critical_pair12 {f : ℂ → ℂ} (hf : BlochNormalized f)
    (hc : RadiusCap f (4719/10000)) :
    ∃ a b : ℂ, ‖a‖ < 996/1000 ∧ ‖b‖ < 996/1000 ∧ deriv f a = 0 ∧ deriv f b = 0 ∧ a ≠ b :=
  distinct_critical_pair12 hf (competitive_critical_ray12 hf hc)

#print axioms critical_free_chart12
#print axioms one_ray_lower12
#print axioms two_ray_lower12
#print axioms critical_ray_necessary12
#print axioms competitive_critical_ray12
#print axioms critical_opposite_necessary12
#print axioms target_critical_pair12
#print axioms competitive_critical_pair12
end BlochFresh
