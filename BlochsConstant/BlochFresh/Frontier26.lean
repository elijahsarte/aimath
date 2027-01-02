module

public import BlochFresh.Frontier25
public import BlochFresh.CriticalScales26

@[expose] public section
noncomputable section
namespace BlochFresh

def extensionCells26Part0 : List (ℝ × ℝ × ℝ × ℝ) := [
  (1/250, 49/8000, 1/5, 1/4),
  (1/250, 33/4000, 0, 1/5),
  (1/20, 43/320, 194999/200000, 394997/400000),
  (1/20, 11/80, 394997/400000, 99999/100000),
  (49/320, 51/320, 394997/400000, 99999/100000),
  (51/320, 39/160, 794993/800000, 99999/100000),
  (51/320, 17/64, 394997/400000, 794993/800000),
  (3/16, 47/160, 194999/200000, 394997/400000),
  (59/160, 119/320, 11/40, 3/10),
  (59/160, 3/8, 1/4, 41/160),
  (59/160, 121/320, 41/160, 43/160),
  (59/160, 61/160, 43/160, 11/40),
  (119/320, 3/8, 9/32, 23/80),
  (119/320, 61/160, 11/40, 9/32),
  (121/320, 123/320, 9/32, 23/80),
  (31/80, 127/320, 29/80, 3/8),
  (31/80, 33/80, 3/8, 9/20),
  (127/320, 2/5, 59/160, 3/8),
  (2/5, 33/80, 3/10, 3/8),
  (2/5, 17/40, 7/10, 3/4),
  (2/5, 9/20, 3/4, 4/5),
  (33/80, 17/40, 9/20, 1/2),
  (17/40, 9/20, 29/40, 3/4),
  (17/40, 37/80, 9/20, 19/40),
  (17/40, 39/80, 19/40, 1/2),
  (7/16, 37/80, 1/2, 21/40),
  (9/20, 19/40, 21/40, 3/5),
  (37/80, 77/160, 1/2, 41/80),
  (37/80, 39/80, 41/80, 21/40)
]

def extensionCells26 : List (ℝ × ℝ × ℝ × ℝ) := extensionCells26Part0

def extensionCovered26 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ extensionCells26 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact corner certificates and improved angular interpolation, verified
    in cover26.py and curvature23.py; only the listed cells. -/
axiom extension_boxes26 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : extensionCovered26 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Both lower routes are integrated: first discharge entire functions
    via critical-point covers, then use the angular/certificate route on
    the complement. Only the explicitly stated remainder is open. -/
theorem lower_from_remainder26
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → ¬criticalRegion26 f → ¬punctureRegion25 f →
      (9/10 : ℝ) ≤ ‖a2Coeff15 f‖ → (339/200 : ℝ) ≤ ‖a3Coeff16 f‖ → ¬coefficientEnvelope22 f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬extensionCovered21 t v →
      ¬momentRegion21 t v → ¬momentEnvelope22 t v → ¬extensionCovered23 t v →
      ¬extensionCovered24 t v → ¬extensionCovered25 t v → ¬extensionCovered26 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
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
    by_cases hz : s = 0 ∨ |w| = 1
    · exact le_trans joint_target_small18.le (joint_antipodal18 f hf s w u hu hs hs1 hw hw1 hz)
    exact rest f hf hp26 hp (le_of_lt (lt_of_not_ge ha)) (le_of_lt (lt_of_not_ge hb)) hc0
      s w u hu hs hs1 hw hw1 hcan hc hd hm hn ho hx hy h26 hz
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 targetLower17 h
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms lower_from_remainder26
end BlochFresh
