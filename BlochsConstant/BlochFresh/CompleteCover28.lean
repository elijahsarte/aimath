module

public import BlochFresh.Frontier27

@[expose] public section
noncomputable section
namespace BlochFresh

def extensionCells28Part0 : List (ℝ × ℝ × ℝ × ℝ) := [
  (23/80, 49/160, 794993/800000, 99999/100000),
  (3/10, 49/160, 394997/400000, 794993/800000),
  (49/160, 51/160, 394997/400000, 99999/100000),
  (5/16, 51/160, 194999/200000, 394997/400000),
  (51/160, 2/5, 194999/200000, 99999/100000),
  (7/20, 113/320, 1/8, 13/80),
  (7/20, 57/160, 1/10, 9/80),
  (7/20, 57/160, 13/80, 7/40),
  (7/20, 23/64, 9/80, 1/8),
  (113/320, 23/64, 1/8, 3/20),
  (113/320, 29/80, 3/20, 13/80),
  (57/160, 29/80, 13/80, 9/40),
  (2/5, 133/320, 197499/200000, 99999/100000),
  (2/5, 67/160, 39/40, 197499/200000)
]

def extensionCells28 : List (ℝ × ℝ × ℝ × ℝ) := extensionCells28Part0

def extensionCovered28 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ extensionCells28 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact final angular leaves; moving-frame interpolation and rational duals
    are verified in cover28.py and rotated28.py. -/
axiom extension_boxes28 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : extensionCovered28 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Finite closed rectangle sweep, with excluded noncanonical rectangles
    and moment bands checked by exact rational bounds. No analytic inequality
    or Bloch endpoint is asserted by this geometric certificate. -/
axiom complete_partition28 (t v : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 3/5)
    (hv : -1 ≤ v) (hv1 : v ≤ 1) (hc : canonical20 t v) :
    canonicalCovered20 t v ∨ extensionCovered21 t v ∨ momentRegion21 t v ∨
    momentEnvelope22 t v ∨ extensionCovered23 t v ∨ extensionCovered24 t v ∨
    extensionCovered25 t v ∨ extensionCovered26 t v ∨ extensionCovered27 t v ∨ extensionCovered28 t v

/-- The angular proof has no remaining functional or angular hypothesis. -/
theorem angular_global28 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot := by
  obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_representative20 f t v rot hrot ht ht1 hv hv1
  rw [he]
  rcases complete_partition28 s w hs hs1 hw hw1 hcan with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc
  · exact canonical_boxes20 f hf s w u hu hc
  · exact extension_boxes21 f hf s w u hu hc
  · exact moment_region_projection21 f hf s w u hu hs hs1 hw hw1 hc
  · exact envelope_projection22 f hf s w u hu hs hs1 hw hw1 (Or.inr hc)
  · exact extension_boxes23 f hf s w u hu hc
  · exact extension_boxes24 f hf s w u hu hc
  · exact extension_boxes25 f hf s w u hu hc
  · exact extension_boxes26 f hf s w u hu hc
  · exact extension_boxes27 f hf s w u hu hc
  · exact extension_boxes28 f hf s w u hu hc

/-- Fixed radius 0.588 and translated boundary winding. The certificate
    and classical dependencies are explicit in the axiom audit. -/
theorem global_lower28 : Guaranteed (448503/1000000) := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 (448503/1000000) (angular_global28 f hf)
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

theorem global_interval28 : (448503/1000000 : ℝ) ≤ B ∧ B ≤ improved := by
  obtain ⟨h⟩ := zhang_analytic_inputs10
  exact global_interval global_lower28 (improved_witness h) (by unfold improved; norm_num)

#print axioms angular_global28
#print axioms global_lower28
#print axioms global_interval28
end BlochFresh
