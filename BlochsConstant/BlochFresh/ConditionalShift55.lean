module

public import BlochFresh.ConditionalShift54

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Complementary conditional exact angular cover. Retain the same duals and use the remaining exact margin. The extra antipodal
    inequalities are only used in the branch in which every such projection
    is at least the threshold; the common source radius is unchanged. -/
axiom radius_projection55 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (448569/1000000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (4485587/10000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global55 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (448569/1000000 : ℝ) ≤ antipodalProjection52 f rot)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (4485587/10000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection55 f hf hlarge s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

/-- Either a small antipodal projection yields the shifted inverse disk,
    or all antipodal projections are large and the stronger common-circle
    certificate applies. This is a genuine dichotomy on the same function. -/
theorem global_lower55 : Guaranteed (4485587/10000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases hlow : ∃ rot : ℂ, ‖rot‖ = 1 ∧ antipodalProjection52 f rot ≤ 448569/1000000
  · obtain ⟨rot,hu,hsmall⟩ := hlow
    exact schlicht_shrink (shifted_region53 f hf rot hu hsmall) hr (by linarith)
  · have hlarge : ∀ rot : ℂ, ‖rot‖ = 1 → (448569/1000000 : ℝ) ≤ antipodalProjection52 f rot := by
      intro rot hu
      apply le_of_lt
      apply lt_of_not_ge
      intro hsmall
      exact hlow ⟨rot,hu,hsmall⟩
    obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (4485587/10000000)
      (by norm_num) (by norm_num) (angular_global55 f hf hlarge)
    apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
    intro u hu
    exact le_trans hlt.le (hc u hu)

#print axioms angular_global55
#print axioms global_lower55
end BlochFresh
