module

public import BlochFresh.JointMeasures18

@[expose] public section
noncomputable section
namespace BlochFresh

/-- A connected rectangular region checked by exact rational corner duals
    and a uniform second derivative interpolation estimate. -/
def rectangle19 (t v : ℝ) : Prop := 3/20 ≤ t ∧ t ≤ 1/4 ∧ |v| ≤ 1/4

axiom joint_rectangle19 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (hc : rectangle19 t v) : (449/1000 : ℝ) ≤ jointProjection18 f t v rot

/-- Only the complement of the old boxes, antipodal boundary, and new
    connected rectangle remains to be established. -/
theorem lower_from_rectangle_remainder19
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      ¬covered18 t v → ¬(t = 0 ∨ |v| = 1) → ¬rectangle19 t v →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply lower_from_joint_remainder18
  intro f hf t v rot hrot ht ht1 hv hv1 hc hb
  by_cases h : rectangle19 t v
  · exact le_trans (le_trans joint_target_small18.le
      (by norm_num : (448507/1000000 : ℝ) ≤ 449/1000))
      (joint_rectangle19 f hf t v rot hrot h)
  · exact rest f hf t v rot hrot ht ht1 hv hv1 hc hb h

/-- A bilinear interpolation inequality: a cell whose four corners have
    certified lower bounds remains above the target if the interpolation
    remainder is small enough. Analytic derivative bounds are external. -/
theorem interpolation_margin19 (f00 f01 f10 f11 a b E target corner actual : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h00 : corner ≤ f00) (h01 : corner ≤ f01)
    (h10 : corner ≤ f10) (h11 : corner ≤ f11)
    (hactual : (1-a)*(1-b)*f00+(1-a)*b*f01+a*(1-b)*f10+a*b*f11-E ≤ actual)
    (ht : target ≤ corner-E) : target ≤ actual := by
  have p00 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)) (sub_nonneg.mpr h00)
  have p01 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) hb) (sub_nonneg.mpr h01)
  have p10 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb1)) (sub_nonneg.mpr h10)
  have p11 := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h11)
  nlinarith only [p00,p01,p10,p11,hactual,ht]

#print axioms lower_from_rectangle_remainder19
#print axioms interpolation_margin19
/-- Adaptive bisection leaves, independently verified using outward integer
    enclosures of all dual residuals and a quadratic interpolation bound. -/
def wideCells19 : List (ℝ × ℝ × ℝ × ℝ) := [
  (1/20, 1/16, 2/5, 1/2),
  (1/20, 1/16, 1/2, 3/5),
  (1/20, 1/16, 3/5, 7/10),
  (1/20, 1/16, 7/10, 4/5),
  (1/20, 3/40, 0, 1/10),
  (1/20, 3/40, 1/10, 1/5),
  (1/20, 3/40, 1/5, 3/10),
  (1/20, 3/40, 3/10, 2/5),
  (1/16, 3/40, 2/5, 1/2),
  (1/16, 3/40, 1/2, 3/5),
  (1/16, 3/40, 3/5, 7/10),
  (1/16, 3/40, 7/10, 4/5),
  (3/40, 7/80, 7/10, 4/5),
  (3/40, 1/10, 0, 1/10),
  (3/40, 1/10, 1/10, 1/5),
  (3/40, 1/10, 1/5, 3/10),
  (3/40, 1/10, 3/10, 2/5),
  (3/40, 1/10, 2/5, 1/2),
  (3/40, 1/10, 1/2, 3/5),
  (3/40, 1/10, 3/5, 7/10),
  (7/80, 1/10, 7/10, 4/5),
  (7/80, 1/10, 4/5, 9/10),
  (1/10, 9/80, 4/5, 9/10),
  (1/10, 1/8, 3/10, 2/5),
  (1/10, 1/8, 2/5, 1/2),
  (1/10, 1/8, 1/2, 3/5),
  (1/10, 1/8, 3/5, 7/10),
  (1/10, 1/8, 7/10, 4/5),
  (1/10, 3/20, 0, 1/10),
  (1/10, 3/20, 1/10, 1/5),
  (1/10, 3/20, 1/5, 3/10),
  (9/80, 1/8, 4/5, 9/10),
  (1/8, 11/80, 4/5, 9/10),
  (1/8, 3/20, 3/10, 2/5),
  (1/8, 3/20, 2/5, 1/2),
  (1/8, 3/20, 1/2, 3/5),
  (1/8, 3/20, 3/5, 7/10),
  (1/8, 3/20, 7/10, 4/5),
  (11/80, 3/20, 4/5, 9/10),
  (3/20, 7/40, 3/5, 7/10),
  (3/20, 7/40, 7/10, 4/5),
  (3/20, 7/40, 4/5, 17/20),
  (3/20, 7/40, 17/20, 9/10),
  (3/20, 1/5, 0, 1/10),
  (3/20, 1/5, 1/10, 1/5),
  (3/20, 1/5, 1/5, 3/10),
  (3/20, 1/5, 3/10, 2/5),
  (3/20, 1/5, 2/5, 1/2),
  (3/20, 1/5, 1/2, 3/5),
  (7/40, 1/5, 3/5, 7/10),
  (7/40, 1/5, 7/10, 4/5),
  (7/40, 1/5, 4/5, 17/20),
  (7/40, 1/5, 17/20, 9/10),
  (1/5, 9/40, 3/10, 2/5),
  (1/5, 9/40, 2/5, 1/2),
  (1/5, 9/40, 1/2, 3/5),
  (1/5, 9/40, 3/5, 7/10),
  (1/5, 9/40, 7/10, 4/5),
  (1/5, 9/40, 4/5, 17/20),
  (1/5, 9/40, 17/20, 9/10),
  (1/5, 1/4, 0, 1/10),
  (1/5, 1/4, 1/10, 1/5),
  (1/5, 1/4, 1/5, 3/10),
  (9/40, 1/4, 3/10, 2/5),
  (9/40, 1/4, 2/5, 1/2),
  (9/40, 1/4, 1/2, 3/5),
  (9/40, 1/4, 3/5, 7/10),
  (9/40, 1/4, 7/10, 3/4),
  (9/40, 1/4, 3/4, 4/5),
  (9/40, 1/4, 4/5, 17/20),
  (1/4, 11/40, 0, 1/10),
  (1/4, 11/40, 1/10, 1/5),
  (1/4, 11/40, 1/5, 3/10),
  (1/4, 11/40, 3/10, 2/5),
  (1/4, 11/40, 2/5, 1/2),
  (1/4, 11/40, 1/2, 11/20),
  (1/4, 11/40, 11/20, 3/5),
  (1/4, 11/40, 3/5, 13/20),
  (1/4, 11/40, 13/20, 7/10),
  (1/4, 11/40, 7/10, 3/4),
  (1/4, 11/40, 3/4, 4/5),
  (11/40, 3/10, 0, 1/20),
  (11/40, 3/10, 1/20, 1/10),
  (11/40, 3/10, 1/10, 3/20),
  (11/40, 3/10, 3/20, 1/5),
  (11/40, 3/10, 1/5, 1/4),
  (1/2, 21/40, 0, 1/20),
  (21/40, 11/20, 0, 1/20),
  (21/40, 11/20, 1/20, 1/10),
  (11/20, 23/40, 0, 1/20),
  (11/20, 23/40, 1/20, 1/10),
  (23/40, 3/5, 0, 1/20),
  (23/40, 3/5, 1/20, 1/10)
]

def wideCovered19 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ wideCells19 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

axiom joint_wide19 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (hc : wideCovered19 t v) : (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

theorem wide_target19 : targetLower17 < (448503/1000000 : ℝ) := by
  have hs : Real.sqrt 3 < (1732051/1000000 : ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hnon := Real.sqrt_nonneg (3 : ℝ)
    by_contra! hn
    have hp := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg hnon (by norm_num : (0 : ℝ) ≤ 1732051/1000000))
    nlinarith
  unfold targetLower17
  linarith

theorem lower_from_wide_remainder19
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      ¬covered18 t v → ¬(t = 0 ∨ |v| = 1) → ¬rectangle19 t v →
      ¬wideCovered19 t v → targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply lower_from_rectangle_remainder19
  intro f hf t v rot hrot ht ht1 hv hv1 hc hb hr
  by_cases h : wideCovered19 t v
  · exact le_trans wide_target19.le (joint_wide19 f hf t v rot hrot h)
  · exact rest f hf t v rot hrot ht ht1 hv hv1 hc hb hr h

#print axioms wide_target19
#print axioms lower_from_wide_remainder19
end BlochFresh
