module

public import BlochFresh.RadialWinding17

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Rational parametrization of the unit circle. -/
def unit18 (t : ℝ) : ℂ :=
  (((1-t^2)/(1+t^2) : ℝ) : ℂ) + (((2*t)/(1+t^2) : ℝ) : ℂ)*Complex.I

def cos18 (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
def thirdWeight18 (t v : ℝ) : ℝ := cos18 t / (cos18 t + cos18 (t*v))
def diffWeight18 (t v : ℝ) : ℝ := thirdWeight18 t v * v * (1+t^2)/(1+(t*v)^2)
def projection18 (f : ℂ → ℂ) (u : ℂ) : ℝ := (f ((147/250 : ℂ)*u)*star u).re

/-- The average projection for a balanced triple, retaining the same map
    in all three directions (no independent directional optimization). -/
def jointProjection18 (f : ℂ → ℂ) (t v : ℝ) (rot : ℂ) : ℝ :=
  ((1-thirdWeight18 t v+diffWeight18 t v)/2)*projection18 f (rot*unit18 t) +
  ((1-thirdWeight18 t v-diffWeight18 t v)/2)*projection18 f (rot*unit18 (-t)) +
  thirdWeight18 t v*projection18 f (rot*(-unit18 (t*v)))

def box18 (t v a b h : ℝ) : Prop := |t-a| ≤ h ∧ |v-b| ≤ h

def coveredPositive18 (t v : ℝ) : Prop :=
  box18 t v (1/10) 0 (35/100000) ∨
  box18 t v (1/5) 0 (69/100000) ∨
  box18 t v (1/5) (1/4) (64/100000) ∨
  box18 t v (1/5) (1/2) (50/100000) ∨
  box18 t v (1/5) (3/4) (25/100000) ∨
  box18 t v (2/5) (1/2) (8/100000) ∨
  box18 t v (1/2) (1/2) (1/100000) ∨
  box18 t v (3/10) (1/4) (31/100000) ∨
  box18 t v (577/1000) (1/2) (5/100000)

def covered18 (t v : ℝ) : Prop := coveredPositive18 t |v|

/-- Verified rational dual combinations and the uniform angular Lipschitz
    estimate. This is only a bound on the nine specified parameter boxes. -/
axiom joint_boxes18 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1)
    (hc : covered18 t v) : (449/1000 : ℝ) ≤ jointProjection18 f t v rot

/-- The antipodal boundary follows from the even-average form of the
    revision-17 rational certificate. It covers all normalized maps. -/
axiom joint_antipodal18 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1)
    (hb : t = 0 ∨ |v| = 1) : (448507/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Classical balanced-measure extremality and minimax. The parameter
    domain contains every balanced measure of at most three atoms,
    after rotation; the signed parameter v retains both angular orderings.
    See RESEARCH18.md. No numerical projection inequality is assumed. -/
axiom center_from_joint18 (f : ℂ → ℂ) (hf : Normalized f) (r : ℝ)
    (h : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 → r ≤ jointProjection18 f t v rot) :
    ∃ c : ℂ, ∀ u : ℂ, ‖u‖ = 1 → r ≤ ((f (((147/250 : ℝ) : ℂ)*u)-c)*star u).re

theorem joint_target_small18 : targetLower17 < (448507/1000000 : ℝ) := by
  have hs : Real.sqrt 3 < (1732051/1000000 : ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hnon := Real.sqrt_nonneg (3 : ℝ)
    by_contra! hn
    have hp := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg hnon (by norm_num : (0 : ℝ) ≤ 1732051/1000000))
    nlinarith
  unfold targetLower17
  linarith

/-- A direct joint-coefficient approach to the global target. The uncovered
    parameter region remains a genuine proof obligation. -/
theorem lower_from_joint_remainder18
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      ¬covered18 t v → ¬(t = 0 ∨ |v| = 1) → targetLower17 ≤ jointProjection18 f t v rot) :
    Guaranteed targetLower17 := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  have h : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 → targetLower17 ≤ jointProjection18 f t v rot := by
    intro t v rot hrot ht ht1 hv hv1
    by_cases hc : covered18 t v
    · exact le_trans (le_trans joint_target_small18.le (by norm_num : (448507/1000000 : ℝ) ≤ 449/1000))
        (joint_boxes18 f hf t v rot hrot ht ht1 hv hv1 hc)
    · by_cases hb : t = 0 ∨ |v| = 1
      · exact le_trans joint_target_small18.le (joint_antipodal18 f hf t v rot hrot ht ht1 hv hv1 hb)
      · exact rest f hf t v rot hrot ht ht1 hv hv1 hc hb
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 targetLower17 h
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms joint_target_small18
#print axioms lower_from_joint_remainder18
end BlochFresh
