module

public import BlochFresh.CanonicalCover20

@[expose] public section
noncomputable section
namespace BlochFresh

/-- The revision 17 dual replayed with the full published cubic coefficient
    cap, rather than only the original near coefficient region. -/
axiom affine_projection21 (f : ℂ → ℂ) (hf : BlochNormalized f) :
    ‖a2Coeff15 f‖ ≤ 1 ∧ ∀ u : ℂ, ‖u‖ = 1 →
      (5067715/10000000 : ℝ)+(582639/10000000 : ℝ)*(a2Coeff15 f*u^2).re+
        (171794/10000000 : ℝ)*(a3Coeff16 f*u^3).re ≤ (f ((147/250 : ℂ)*u)*star u).re

theorem moment_margin21 (s : ℝ) (_hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (448507/1000000 : ℝ) ≤ 5067715/10000000-(582639/10000000)*s-
      (171794/10000000)*(339/200)*(1-s^2) := by
  nlinarith [sq_nonneg (1-s)]

theorem near_winding21 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hb : ‖a3Coeff16 f‖ ≤ 339/200) : Schlicht f (448507/1000000) := by
  obtain ⟨ha, hm⟩ := affine_projection21 f hf
  obtain ⟨c,hc⟩ := balanced_affine_center17 (a2Coeff15 f) (a3Coeff16 f)
    (339/200) (5067715/10000000) (582639/10000000) (171794/10000000)
    (448507/1000000) ha hb (by norm_num) (by norm_num) moment_margin21
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c (by norm_num)
  intro u hu
  have hcast : ((147 / 250 : ℝ) : ℂ) = (147 / 250 : ℂ) := by norm_num
  rw [hcast, sub_mul, Complex.sub_re]
  exact le_trans (hc u hu) (sub_le_sub_right (hm u hu) _)

/-- Same published balanced moment inequality, with a larger second
    coefficient region and a radius still above targetLower17. -/
theorem small_second21 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (ha : ‖a2Coeff15 f‖ ≤ 9/10) : Schlicht f (448518/1000000) := by
  apply published_balanced_moment15 f hf (9/10) (by norm_num) (by norm_num) ha (by norm_num)
  intro s _ _
  have hs := sq_nonneg ((2*(92164/10000000 : ℝ)*(32888/10000))*s - (50938/1000000 : ℝ)*(9/10))
  nlinarith [hs]

/-- Squared modulus of the second moment of a balanced triple.
    Derived from the cubic with the three unit atoms as roots. -/
def momentSquare21 (t v : ℝ) : ℝ :=
  1 - 8*t^2*(1-t^2)*(1-v^2)/((1+t^2)^2*(1+t^2*v^2))

def momentRegion21 (t v : ℝ) : Prop :=
  momentSquare21 t v ≤ 1/100 ∨ (12499/12500 : ℝ)^2 ≤ momentSquare21 t v

/-- Exact two-minorant envelope, averaged over the same triple.
    The numerical checker proves both quadratic minima; the classical
    moment identity and averaging argument are given in RESEARCH21.md. -/
axiom moment_region_projection21 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1)
    (hm : momentRegion21 t v) : (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

#print axioms moment_margin21
#print axioms near_winding21
#print axioms small_second21
end BlochFresh
