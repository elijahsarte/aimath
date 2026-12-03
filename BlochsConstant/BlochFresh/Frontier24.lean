module

public import BlochFresh.CurvatureCover23

@[expose] public section
noncomputable section
namespace BlochFresh

def extensionCells24 : List (ℝ × ℝ × ℝ × ℝ) := [
  (1/80, 1/20, 9/10, 189999/200000),
  (1/40, 1/32, 17/20, 9/10),
  (3/20, 2/5, 19/20, 194999/200000),
  (13/40, 27/80, 9/40, 1/4),
  (13/40, 7/20, 1/4, 11/40),
  (13/40, 7/20, 17/20, 7/8),
  (13/40, 29/80, 7/8, 9/10),
  (13/40, 59/160, 11/40, 3/10),
  (13/40, 3/8, 3/10, 13/40),
  (13/40, 61/160, 13/40, 7/20),
  (13/40, 31/80, 7/20, 3/8),
  (13/40, 2/5, 4/5, 17/20),
  (27/80, 57/160, 7/40, 9/40),
  (7/20, 29/80, 9/40, 1/4),
  (7/20, 31/80, 3/8, 2/5),
  (29/80, 59/160, 21/80, 11/40),
  (29/80, 31/80, 2/5, 9/20),
  (29/80, 2/5, 9/20, 1/2),
  (29/80, 2/5, 21/40, 27/40),
  (29/80, 2/5, 17/20, 7/8),
  (29/80, 7/16, 1/2, 21/40),
  (3/8, 2/5, 7/8, 9/10),
  (2/5, 17/40, 13/20, 7/10),
  (2/5, 17/40, 19/20, 39/40),
  (33/80, 9/20, 21/40, 3/5),
  (33/80, 9/20, 17/20, 9/10),
  (17/40, 9/20, 3/5, 29/40),
  (17/40, 9/20, 33/40, 17/20)
]

def extensionCovered24 (t v : ℝ) : Prop :=
  ∃ a b c d : ℝ, (a,b,c,d) ∈ extensionCells24 ∧ a ≤ t ∧ t ≤ b ∧ c ≤ |v| ∧ |v| ≤ d

/-- Exact corner certificates and improved angular interpolation, verified
    in cover24.py and curvature23.py; only the listed cells. -/
axiom extension_boxes24 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1) (hc : extensionCovered24 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

theorem lower_from_remainder24
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → (9/10 : ℝ) ≤ ‖a2Coeff15 f‖ →
      (339/200 : ℝ) ≤ ‖a3Coeff16 f‖ → ¬coefficientEnvelope22 f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬extensionCovered21 t v →
      ¬momentRegion21 t v → ¬momentEnvelope22 t v → ¬extensionCovered23 t v → ¬extensionCovered24 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply lower_from_remainder23
  intro f hf ha hb he t v rot hrot ht ht1 hv hv1 hcan hc hd hm hn ho hz
  by_cases hx : extensionCovered24 t v
  · exact le_trans wide_target19.le (extension_boxes24 f hf t v rot hrot hx)
  exact rest f hf ha hb he t v rot hrot ht ht1 hv hv1 hcan hc hd hm hn ho hx hz

#print axioms lower_from_remainder24
end BlochFresh
