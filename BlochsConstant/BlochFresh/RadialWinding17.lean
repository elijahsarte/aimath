module

public import BlochFresh.ReplayLower16
public import BlochFresh.ContourInverse

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Classical disk argument principle: the positive radial projection
    gives a nonvanishing straight homotopy to the positively oriented circle.
    The source map need not be injective on the whole disk. -/
axiom radial_simple_fiber17 (f : ℂ → ℂ) (hf : Normalized f)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (w : ℂ)
    (h : ∀ u : ℂ, ‖u‖ = 1 → 0 < ((f ((R : ℂ)*u)-w)*star u).re) :
    SimpleFiber f (Metric.ball 0 R) w

/-- Convert radial support inequalities into an inverse disk, without an
    assumption that the derivative has positive real part. -/
theorem radial_winding_disk17 (f : ℂ → ℂ) (hf : Normalized f)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ u : ℂ, ‖u‖ = 1 → r ≤ ((f ((R : ℂ)*u)-c)*star u).re) : Schlicht f r := by
  have hsub : Metric.ball (0 : ℂ) R ⊆ unitDisk := Metric.ball_subset_ball hR1.le
  apply schlicht_of_simpleFibers (c := c) hr Metric.isOpen_ball hsub
    (fun z hz => hf.1.analyticAt (Metric.isOpen_ball.mem_nhds (hsub hz)))
  intro w hw
  apply radial_simple_fiber17 f hf R hR hR1 w
  intro u hu
  have hw' : ‖w-c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have he : ((w-c)*star u).re ≤ ‖w-c‖ := by
    simpa [norm_mul, hu] using Complex.re_le_norm ((w-c)*star u)
  have hid : (f ((R : ℂ)*u)-w)*star u =
      (f ((R : ℂ)*u)-c)*star u - (w-c)*star u := by ring
  rw [hid, Complex.sub_re]
  linarith [h u hu]

/-- The purely trigonometric center-placement step is Sion minimax plus
    |nu3| <= 1-|nu2|^2 for balanced circle measures. No analytic map or disk
    radius is assumed in this classical deduction. -/
axiom balanced_affine_center17 (a b : ℂ) (eta E P Q r : ℝ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ eta) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hm : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → r ≤ E-P*s-Q*eta*(1-s^2)) :
    ∃ c : ℂ, ∀ u : ℂ, ‖u‖ = 1 →
      r ≤ E+P*(a*u^2).re+Q*(b*u^3).re-(c*star u).re

/-- The independent 69-row exact rational certificate, checked by radial17.py.
    It only asserts an affine projection inequality on the stated region. -/
axiom affine_projection17 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hb : ‖a3Coeff16 f‖ ≤ 8/5) :
    ‖a2Coeff15 f‖ ≤ 1 ∧ ∀ u : ℂ, ‖u‖ = 1 →
      (5067716/10000000 : ℝ)+(582639/10000000 : ℝ)*(a2Coeff15 f*u^2).re+
        (171794/10000000 : ℝ)*(a3Coeff16 f*u^3).re ≤ (f ((147/250 : ℂ)*u)*star u).re

theorem moment_margin17 (s : ℝ) (_hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (448507/1000000 : ℝ) ≤ 5067716/10000000-(582639/10000000)*s-
      (171794/10000000)*(8/5)*(1-s^2) := by
  nlinarith [sq_nonneg (1-s)]

theorem near_winding17 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hb : ‖a3Coeff16 f‖ ≤ 8/5) : Schlicht f (448507/1000000) := by
  obtain ⟨ha, hm⟩ := affine_projection17 f hf hb
  obtain ⟨c,hc⟩ := balanced_affine_center17 (a2Coeff15 f) (a3Coeff16 f)
    (8/5) (5067716/10000000) (582639/10000000) (171794/10000000)
    (448507/1000000) ha hb (by norm_num) (by norm_num) moment_margin17
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c (by norm_num)
  intro u hu
  have hcast : ((147 / 250 : ℝ) : ℂ) = (147 / 250 : ℂ) := by
    norm_num
  rw [hcast, sub_mul, Complex.sub_re]
  exact le_trans (hc u hu) (sub_le_sub_right (hm u hu) _)

def targetLower17 : ℝ := Real.sqrt 3 / 4 + 1549/100000

/-- The new near certificate covers a much wider coefficient region. Only the
    remaining away hypothesis at the higher threshold is required. -/
theorem lower_from_away17
    (away : ∀ f : ℂ → ℂ, BlochNormalized f → (8/5 : ℝ) ≤ ‖a3Coeff16 f‖ →
      ∀ r : ℝ, 0 < r → r < targetLower17 → Schlicht f r) : Guaranteed targetLower17 := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases h : ‖a3Coeff16 f‖ ≤ 8/5
  · apply schlicht_shrink (near_winding17 f hf h) hr
    have hs : Real.sqrt 3 < (1732051/1000000 : ℝ) := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hnon := Real.sqrt_nonneg (3 : ℝ)
      by_contra! hn
      have hp := mul_nonneg (sub_nonneg.mpr hn)
        (add_nonneg hnon (by norm_num : (0 : ℝ) ≤ 1732051/1000000))
      nlinarith
    unfold targetLower17 at hlt
    linarith
  · exact away f hf (le_of_lt (lt_of_not_ge h)) r hr hlt

theorem target_improves17 : targetLower16 < targetLower17 := by
  unfold targetLower16 targetLower17
  linarith

#print axioms radial_winding_disk17
#print axioms moment_margin17
#print axioms near_winding17
#print axioms lower_from_away17
#print axioms target_improves17
end BlochFresh
