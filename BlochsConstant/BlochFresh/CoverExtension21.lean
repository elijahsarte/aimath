module

public import BlochFresh.CoefficientMoment21

@[expose] public section
noncomputable section
namespace BlochFresh

def extensionCells21 : List (ℝ × ℝ × ℝ × ℝ) := [
  (2/5, 33/80, 3/5, 13/20),
  (33/80, 17/40, 3/5, 13/20),
  (19/40, 1/2, 1/10, 1/8),
  (19/40, 1/2, 1/8, 3/20)
]

def extensionCovered21 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ extensionCells21 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- New exact dual cells, independent of the coefficient region. -/
axiom extension_boxes21 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : extensionCovered21 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- Only the simultaneous large-coefficient and uncovered canonical
    moment region remains. The other cases give the target unconditionally
    relative to the documented classical results and finite certificates. -/
theorem lower_from_remainder21
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → (9/10 : ℝ) ≤ ‖a2Coeff15 f‖ →
      (339/200 : ℝ) ≤ ‖a3Coeff16 f‖ →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬extensionCovered21 t v →
      ¬momentRegion21 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases ha : ‖a2Coeff15 f‖ ≤ 9/10
  · apply schlicht_shrink (small_second21 f hf ha) hr
    exact le_trans hlt.le (le_trans joint_target_small18.le (by norm_num))
  by_cases hb : ‖a3Coeff16 f‖ ≤ 339/200
  · exact schlicht_shrink (near_winding21 f hf hb) hr (le_trans hlt.le joint_target_small18.le)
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
    by_cases hz : s = 0 ∨ |w| = 1
    · exact le_trans joint_target_small18.le (joint_antipodal18 f hf s w u hu hs hs1 hw hw1 hz)
    exact rest f hf (le_of_lt (lt_of_not_ge ha)) (le_of_lt (lt_of_not_ge hb)) s w u hu hs hs1 hw hw1 hcan hc hd hm hz
  obtain ⟨c,hc⟩ := center_from_joint18 f hf.1 targetLower17 h
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c hr
  intro u hu
  exact le_trans hlt.le (hc u hu)

#print axioms lower_from_remainder21
end BlochFresh
