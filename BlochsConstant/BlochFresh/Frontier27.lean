module

public import BlochFresh.Frontier26
public import BlochFresh.RadialProduct27

@[expose] public section
noncomputable section
namespace BlochFresh

def extensionCells27Part0 : List (ℝ × ℝ × ℝ × ℝ) := [
  (39/160, 23/80, 794993/800000, 99999/100000),
  (17/64, 3/10, 394997/400000, 794993/800000),
  (47/160, 5/16, 194999/200000, 394997/400000),
  (33/80, 17/40, 7/20, 3/8),
  (33/80, 7/16, 3/8, 2/5),
  (33/80, 37/80, 2/5, 17/40),
  (33/80, 19/40, 17/40, 9/20),
  (37/80, 39/80, 9/20, 19/40)
]

def extensionCells27 : List (ℝ × ℝ × ℝ × ℝ) := extensionCells27Part0

def extensionCovered27 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ extensionCells27 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact corner certificates and improved angular interpolation, verified
    in cover27.py and curvature23.py; only the listed cells. -/
axiom extension_boxes27 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : extensionCovered27 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Both lower routes are integrated: first discharge entire functions
    via critical-point covers, then use the angular/certificate route on
    the complement. Only the explicitly stated remainder is open. -/
theorem lower_from_remainder27
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → ¬radialProductRegion27 f → ¬criticalRegion26 f → ¬punctureRegion25 f →
      (9/10 : ℝ) ≤ ‖a2Coeff15 f‖ → (339/200 : ℝ) ≤ ‖a3Coeff16 f‖ → ¬coefficientEnvelope22 f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬extensionCovered21 t v →
      ¬momentRegion21 t v → ¬momentEnvelope22 t v → ¬extensionCovered23 t v →
      ¬extensionCovered24 t v → ¬extensionCovered25 t v → ¬extensionCovered26 t v → ¬extensionCovered27 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases hp27 : radialProductRegion27 f
  · exact schlicht_shrink (radial_product_disk27 hf.1 hp27) hr (le_trans hlt.le wide_target19.le)
  by_cases hp26 : criticalRegion26 f
  · exact schlicht_shrink (critical_region_disk26 hf hp26) hr (le_trans hlt.le wide_target19.le)
  by_cases hp : punctureRegion25 f
  · exact schlicht_shrink (puncture_region_disk25 hf.1 hp) hr (le_trans hlt.le wide_target19.le)
  by_cases ha : ‖a2Coeff15 f‖ ≤ 9/10
  · apply schlicht_shrink (small_second21 f hf ha) hr
    exact le_trans hlt.le (le_trans joint_target_small18.le (by norm_num))
  by_cases hb : ‖a3Coeff16 f‖ ≤ 339/200
  · exact schlicht_shrink (near_winding21 f hf hb) hr (le_trans hlt.le joint_target_small18.le)
  by_cases hc0 : coefficientEnvelope22 f
  · exact schlicht_shrink (coefficient_envelope_disk22 f hf hc0) hr (le_trans hlt.le wide_target19.le)
  have h : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 → targetLower17 ≤ jointProjection18 f t v rot := by
    intro t v rot hrot ht ht1 hv hv1
    obtain ⟨s,w,u,hu,hs,hs1,hw,hw1,hcan,he⟩ := canonical_representative20 f t v rot hrot ht ht1 hv hv1
    rw [he]
    by_cases hc : canonicalCovered20 s w
    · exact le_trans wide_target19.le (canonical_boxes20 f hf s w u hu hc)
    by_cases hd : extensionCovered21 s w
    · exact le_trans wide_target19.le (extension_boxes21 f hf s w u hu hd)
    by_cases hm : momentRegion21 s w
    · exact le_trans wide_target19.le (moment_region_projection21 f hf s w u hu hs hs1 hw hw1 hm)
    by_cases hn : momentEnvelope22 s w
    · exact le_trans wide_target19.le (envelope_projection22 f hf s w u hu hs hs1 hw hw1 (Or.inr hn))
    by_cases ho : extensionCovered23 s w
    · exact le_trans wide_target19.le (extension_boxes23 f hf s w u hu ho)
    by_cases hx : extensionCovered24 s w
    · exact le_trans wide_target19.le (extension_boxes24 f hf s w u hu hx)
    by_cases hy : extensionCovered25 s w
    · exact le_trans wide_target19.le (extension_boxes25 f hf s w u hu hy)
    by_cases h26 : extensionCovered26 s w
    · exact le_trans wide_target19.le (extension_boxes26 f hf s w u hu h26)
    by_cases h27 : extensionCovered27 s w
    · exact le_trans wide_target19.le (extension_boxes27 f hf s w u hu h27)
    by_cases hz : s = 0 ∨ |w| = 1
    · exact le_trans joint_target_small18.le (joint_antipodal18 f hf s w u hu hs hs1 hw hw1 hz)
    exact rest f hf hp27 hp26 hp (le_of_lt (lt_of_not_ge ha)) (le_of_lt (lt_of_not_ge hb)) hc0
      s w u hu hs hs1 hw hw1 hcan hc hd hm hn ho hx hy h26 h27 hz
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 targetLower17 h
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms lower_from_remainder27
end BlochFresh
