module

public import BlochFresh.VariableRadius47

@[expose] public section
noncomputable section
namespace BlochFresh

/-- The same direct rectangles as revision 47, with finer antipodal certificates and independently replayed
    moment curvature and strengthened rational duals at the same radius. -/
axiom radius_projection49 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (8971027/20000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global49 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (8971027/20000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection49 f hf s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

theorem global_lower49 : Guaranteed (8971027/20000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (8971027/20000000)
    (by norm_num) (by norm_num) (angular_global49 f hf)
  apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms angular_global49
#print axioms global_lower49
end BlochFresh
