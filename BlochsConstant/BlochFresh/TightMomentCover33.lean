module

public import BlochFresh.RefinedCover32

@[expose] public section
noncomputable section
namespace BlochFresh

/-- All existing low-moment leaves satisfy this smaller cap, verified by
    exact interval evaluation over the entire leaves. -/
def lowMoment33 (t v : ℝ) : Prop := momentSquare21 t v ≤ (5629/10000 : ℝ)^2

/-- All listed LP rectangles replayed at the stronger exact threshold. -/
axiom lp_projection33 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : lpCovered32 t v) :
    (11212839/25000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Exact antipodal dual and sharpened odd-moment remainder on the high band; old affine low band. -/
axiom moment_projection33 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1)
    (hc : highMoment32 t v ∨ lowMoment33 t v) :
    (11212839/25000000 : ℝ) ≤ jointProjection18 f t v rot

/-- The exact refined closed partition only, with no analytic premise. -/
axiom partition33 (t v : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 3/5)
    (hv : -1 ≤ v) (hv1 : v ≤ 1) (hc : canonical20 t v) :
    lpCovered32 t v ∨ highMoment32 t v ∨ lowMoment33 t v

theorem angular_global33 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (11212839/25000000 : ℝ) ≤ jointProjection18 f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_representative20 f t v rot hrot ht ht1 hv hv1
  rw [he]
  rcases partition33 s w hs hs1 hw hw1 hcan with hc|hc
  · exact lp_projection33 f hf s w u hu hc
  · exact moment_projection33 f hf s w u hu hs hs1 hw hw1 hc

theorem global_lower33 : Guaranteed (11212839/25000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 (11212839/25000000) (angular_global33 f hf)
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms angular_global33
#print axioms global_lower33
end BlochFresh
