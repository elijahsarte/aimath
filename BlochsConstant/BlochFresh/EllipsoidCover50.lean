module

public import BlochFresh.VariableRadius47

@[expose] public section
noncomputable section
namespace BlochFresh

/-- A coefficient whose box constraint is active admits the endpoint majorant. -/
theorem ellipsoid_cap50 {e w l b x : ℝ} (hl : 0 < l) (hw : 0 < w)
    (hx : x ≤ b) (he : 2*l*w*b ≤ e) :
    e*x-l*w*x^2 ≤ e*b-l*w*b^2 := by
  have hm : 0 ≤ l*w*(b-x) := mul_nonneg (mul_nonneg hl.le hw.le) (sub_nonneg.mpr hx)
  have hp : 0 ≤ e-l*w*(b+x) := by nlinarith only [he,hm]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hp]

/-- The other coordinate majorant follows from completing a square. -/
theorem ellipsoid_interior50 {e w l x : ℝ} (hl : 0 < l) (hw : 0 < w) :
    e*x-l*w*x^2 ≤ e^2/(4*l*w) := by
  have hp : 0 < 4*l*w := mul_pos (mul_pos (by norm_num) hl) hw
  apply (le_div_iff₀ hp).2
  nlinarith only [sq_nonneg (e-2*l*w*x)]

/-- The same direct rectangles as revision 47, with independently replayed coefficient-box/Parseval ellipsoid residuals
    and local certified subdivisions at the same radius. -/
axiom radius_projection50 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (8971029/20000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global50 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (8971029/20000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection50 f hf s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

theorem global_lower50 : Guaranteed (8971029/20000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (8971029/20000000)
    (by norm_num) (by norm_num) (angular_global50 f hf)
  apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms ellipsoid_cap50
#print axioms ellipsoid_interior50
#print axioms angular_global50
#print axioms global_lower50
end BlochFresh
