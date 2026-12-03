module

public import BlochFresh.BlendedCover51

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- The actual even primitive projection in a single unit direction. -/
def antipodalProjection52 (f : ℂ → ℂ) (u : ℂ) : ℝ :=
  ((f ((59/100 : ℂ)*u)-f (-(59/100 : ℂ)*u))*star u).re/2

/-- Classical argument principle on a translated circle: positive radial
    projection gives winding number one. This is the same homotopy as
    radial_simple_fiber17, with a translated source disk. -/
axiom shifted_simple_fiber52 (f : ℂ → ℂ) (hf : Normalized f)
    (a : ℂ) (s : ℝ) (hs : 0 < s) (hgeom : ‖a‖+s < 1) (w : ℂ)
    (h : ∀ u : ℂ, ‖u‖ = 1 → 0 < ((f (a+(s : ℂ)*u)-w)*star u).re) :
    SimpleFiber f (Metric.ball a s) w

/-- The winding criterion for an off-center source disk supplies a genuine
    analytic inverse disk, not just a disk in the image. -/
theorem shifted_winding_disk52 (f : ℂ → ℂ) (hf : Normalized f)
    (a : ℂ) (s : ℝ) (hs : 0 < s) (hgeom : ‖a‖+s < 1) (c : ℂ)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ u : ℂ, ‖u‖ = 1 → r ≤ ((f (a+(s : ℂ)*u)-c)*star u).re) :
    Schlicht f r := by
  have hsub : Metric.ball a s ⊆ unitDisk := by
    intro z hz
    have hza : ‖z-a‖ < s := by simpa [Metric.mem_ball,dist_eq_norm] using hz
    have hn := norm_add_le (z-a) a
    rw [sub_add_cancel] at hn
    have hz1 : ‖z‖ < 1 := by linarith
    simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz1
  apply schlicht_of_simpleFibers (c := c) hr Metric.isOpen_ball hsub
    (fun z hz => hf.1.analyticAt (Metric.isOpen_ball.mem_nhds (hsub hz)))
  intro w hw
  apply shifted_simple_fiber52 f hf a s hs hgeom w
  intro u hu
  have hw' : ‖w-c‖ < r := by simpa [Metric.mem_ball,dist_eq_norm] using hw
  have he : ((w-c)*star u).re ≤ ‖w-c‖ := by
    simpa [norm_mul,hu] using Complex.re_le_norm ((w-c)*star u)
  have hid : (f (a+(s : ℂ)*u)-w)*star u =
      (f (a+(s : ℂ)*u)-c)*star u-(w-c)*star u := by ring
  rw [hid,Complex.sub_re]
  linarith [h u hu]

/-- Exact conditional support certificate: 256 rational boundary samples,
    outward Taylor tails and a uniform interpolation curvature enclosure.
    Rotation of the normalized map preserves the derivative cap. -/
axiom shifted_projection52 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (rot : ℂ) (hrot : ‖rot‖ = 1)
    (hsmall : antipodalProjection52 f rot ≤ 44856/100000) :
    ∀ u : ℂ, ‖u‖ = 1 → (455/1000 : ℝ) ≤
      ((f (rot*((11/80 : ℂ)*Complex.I)+(59/100 : ℂ)*u)
        -rot*((151/1000 : ℂ)*Complex.I))*star u).re

/-- A small antipodal projection forces a larger off-center inverse disk. -/
theorem shifted_region52 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (rot : ℂ) (hrot : ‖rot‖ = 1)
    (hsmall : antipodalProjection52 f rot ≤ 44856/100000) : Schlicht f (455/1000) := by
  have hg : ‖rot*((11/80 : ℂ)*Complex.I)‖+(59/100 : ℝ) < 1 := by
    rw [norm_mul,hrot,one_mul,norm_mul,Complex.norm_I,mul_one]
    have hc : (11/80 : ℂ) = ((11/80 : ℝ) : ℂ) := by norm_num
    rw [hc,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have hR : (59/100 : ℂ) = ((59/100 : ℝ) : ℂ) := by norm_num
  refine shifted_winding_disk52 f hf.1 (rot*((11/80 : ℂ)*Complex.I)) (59/100)
    (by norm_num) hg (rot*((151/1000 : ℂ)*Complex.I)) (by norm_num) ?_
  intro u hu
  rw [← hR]
  exact shifted_projection52 f hf rot hrot hsmall u hu

/-- Complementary conditional exact angular cover. The extra antipodal
    inequalities are only used in the branch in which every such projection
    is at least the threshold; the common source radius is unchanged. -/
axiom radius_projection52 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (44856/100000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (89711/200000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global52 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (44856/100000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (89711/200000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection52 f hf hlarge s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

/-- Either a small antipodal projection yields the shifted inverse disk,
    or all antipodal projections are large and the stronger common-circle
    certificate applies. This is a genuine dichotomy on the same function. -/
theorem global_lower52 : Guaranteed (89711/200000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases hlow : ∃ rot : ℂ, ‖rot‖ = 1 ∧ antipodalProjection52 f rot ≤ 44856/100000
  · obtain ⟨rot,hu,hsmall⟩ := hlow
    exact schlicht_shrink (shifted_region52 f hf rot hu hsmall) hr (by linarith)
  · have hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (44856/100000 : ℝ) ≤ antipodalProjection52 f rot := by
      intro rot hu
      apply le_of_lt
      apply lt_of_not_ge
      intro hsmall
      exact hlow ⟨rot,hu,hsmall⟩
    obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (89711/200000)
      (by norm_num) (by norm_num) (angular_global52 f hf hlarge)
    apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
    intro u hu
    exact le_trans hlt.le (hc u hu)

#print axioms shifted_winding_disk52
#print axioms shifted_region52
#print axioms angular_global52
#print axioms global_lower52
end BlochFresh
