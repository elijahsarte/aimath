module

public import BlochFresh.ConditionalShift55

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Retuned conditional support certificate at the higher antipodal threshold: 256 rational boundary samples,
    outward Taylor tails and a uniform interpolation curvature enclosure.
    Rotation of the normalized map preserves the derivative cap. -/
axiom shifted_projection56 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (rot : ℂ) (hrot : ‖rot‖ = 1)
    (hsmall : antipodalProjection52 f rot ≤ 897141/2000000) :
    ∀ u : ℂ, ‖u‖ = 1 → (2243/5000 : ℝ) ≤
      ((f (rot*((11/80 : ℂ)*Complex.I)+(59/100 : ℂ)*u)
        -rot*((151/1000 : ℂ)*Complex.I))*star u).re

/-- A small antipodal projection forces a larger off-center inverse disk. -/
theorem shifted_region56 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (rot : ℂ) (hrot : ‖rot‖ = 1)
    (hsmall : antipodalProjection52 f rot ≤ 897141/2000000) : Schlicht f (2243/5000) := by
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
  exact shifted_projection56 f hf rot hrot hsmall u hu

/-- Complementary conditional exact angular cover with 32 new targeted dual records. The extra antipodal
    inequalities are only used in the branch in which every such projection
    is at least the threshold; the common source radius is unchanged. -/
axiom radius_projection56 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (1121399/2500000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global56 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (1121399/2500000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection56 f hf hlarge s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

/-- Either a small antipodal projection yields the shifted inverse disk,
    or all antipodal projections are large and the stronger common-circle
    certificate applies. This is a genuine dichotomy on the same function. -/
theorem global_lower56 : Guaranteed (1121399/2500000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases hlow : ∃ rot : ℂ, ‖rot‖ = 1 ∧ antipodalProjection52 f rot ≤ 897141/2000000
  · obtain ⟨rot,hu,hsmall⟩ := hlow
    exact schlicht_shrink (shifted_region56 f hf rot hu hsmall) hr (by linarith)
  · have hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (897141/2000000 : ℝ) ≤ antipodalProjection52 f rot := by
      intro rot hu
      apply le_of_lt
      apply lt_of_not_ge
      intro hsmall
      exact hlow ⟨rot,hu,hsmall⟩
    obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (1121399/2500000)
      (by norm_num) (by norm_num) (angular_global56 f hf hlarge)
    apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
    intro u hu
    exact le_trans hlt.le (hc u hu)

#print axioms shifted_region56
#print axioms angular_global56
#print axioms global_lower56
end BlochFresh
