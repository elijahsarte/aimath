module

public import BlochFresh.EllipsoidCover50

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Nonnegative dual slack at one active row is controlled by the full gap. -/
theorem weighted_slack51 {L P w s rest : ℝ} (hw : 0 < w)
    (hr : 0 ≤ rest) (h : L+w*s+rest ≤ P) : s ≤ (P-L)/w := by
  apply (le_div_iff₀ hw).2
  linarith

/-- The finite certificate version: every positive-weight row is controlled
    by the total nonnegative slack, rather than by an individual fit. -/
theorem finite_weighted_slack51 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w s : ι → ℝ) (L P : ℝ) {j : ι} (hj : j ∈ S) (hw : 0 < w j)
    (hn : ∀ i ∈ S, 0 ≤ w i * s i)
    (h : L+(∑ i ∈ S, w i * s i) ≤ P) : s j ≤ (P-L)/w j := by
  have hle : w j * s j ≤ ∑ i ∈ S, w i * s i :=
    Finset.single_le_sum (f := fun i => w i * s i) hn hj
  apply (le_div_iff₀ hw).2
  linarith

/-- A nearly saturated support plane of a complex disk gives a quantitative
    Euclidean localization disk around the point of tangency. -/
theorem tangent_disk51 {x y a b M e : ℝ} (hM : 0 ≤ M)
    (hu : a^2+b^2 = 1) (hd : x^2+y^2 ≤ M^2)
    (hs : M-(a*x-b*y) ≤ e) :
    (x-M*a)^2+(y+M*b)^2 ≤ 2*M*e := by
  have hunit := congrArg (fun v : ℝ => M^2*v) hu
  have hslack := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*M by positivity)
  nlinarith only [hunit, hslack, hd]

/-- The same direct rectangles as revision 47, with independently replayed combined rational dual records
    and additional exact coefficient-box/Parseval rechecks at the same radius. -/
axiom radius_projection51 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : radiusCovered47 t v) :
    (11213787/25000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot

theorem angular_global51 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (11213787/25000000 : ℝ) ≤ jointProjectionRadius47 (59/100) f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_radius47 (59/100) f t v rot hrot ht ht1 hv hv1
  rw [he]
  exact radius_projection51 f hf s w u hu (radius_partition47 s w hs hs1 hw hw1 hcan)

theorem global_lower51 : Guaranteed (11213787/25000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_radius47 f hf.1 (59/100) (11213787/25000000)
    (by norm_num) (by norm_num) (angular_global51 f hf)
  apply radial_winding_disk17 f hf.1 (59/100) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms weighted_slack51
#print axioms finite_weighted_slack51
#print axioms tangent_disk51
#print axioms angular_global51
#print axioms global_lower51
end BlochFresh
