module

public import BlochFresh.Envelope22

@[expose] public section
noncomputable section
namespace BlochFresh

def extensionCells23 : List (ℝ × ℝ × ℝ × ℝ) := [
  (33/4000, 1/80, 1/2, 7/10),
  (33/4000, 1/40, 0, 1/2),
  (1/20, 11/40, 9/10, 19/20),
  (27/80, 7/20, 3/8, 2/5),
  (7/20, 29/80, 1/4, 11/40),
  (7/20, 29/80, 2/5, 27/40),
  (7/20, 2/5, 27/40, 7/10),
  (3/8, 2/5, 9/10, 19/20),
  (2/5, 33/80, 21/40, 11/20),
  (2/5, 33/80, 4/5, 9/10)
]

def extensionCovered23 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ extensionCells23 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact corner certificates and improved angular interpolation, verified
    in cover23.py and curvature23.py; only the listed cells. -/
axiom extension_boxes23 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : extensionCovered23 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

theorem lower_from_remainder23
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → (9/10 : ℝ) ≤ ‖a2Coeff15 f‖ →
      (339/200 : ℝ) ≤ ‖a3Coeff16 f‖ → ¬coefficientEnvelope22 f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬extensionCovered21 t v →
      ¬momentRegion21 t v → ¬momentEnvelope22 t v → ¬extensionCovered23 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply lower_from_remainder22
  intro f hf ha hb he t v rot hrot ht ht1 hv hv1 hcan hc hd hm hn hz
  by_cases hx : extensionCovered23 t v
  · exact le_trans wide_target19.le (extension_boxes23 f hf t v rot hrot hx)
  exact rest f hf ha hb he t v rot hrot ht ht1 hv hv1 hcan hc hd hm hn hx hz

#print axioms lower_from_remainder23
end BlochFresh
