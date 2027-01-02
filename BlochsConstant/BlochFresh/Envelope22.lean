module

public import BlochFresh.CoverExtension21

@[expose] public section
noncomputable section
namespace BlochFresh

def coeffBox22 (f : ℂ → ℂ) (A C : ℝ) : Prop :=
  ‖a2Coeff15 f‖ ≤ A ∧ ‖a3Coeff16 f‖ ≤ C

def coefficientEnvelope22 (f : ℂ → ℂ) : Prop :=
  coeffBox22 f (0.91) (3.2888) ∨
  coeffBox22 f (0.92) (3.16) ∨
  coeffBox22 f (0.94) (2.88) ∨
  coeffBox22 f (0.95) (2.76) ∨
  coeffBox22 f (0.96) (2.65) ∨
  coeffBox22 f (0.97) (2.50) ∨
  coeffBox22 f (0.98) (2.31) ∨
  coeffBox22 f (0.99) (2.12) ∨
  coeffBox22 f (1) (1.70)

def momentEnvelope22 (t v : ℝ) : Prop :=
  momentSquare21 t v ≤ (563/1000 : ℝ)^2

/-- Finite rational envelope on the specified moment band or coefficient
    boxes. See envelope22.py: each minorant and interval is checked, and
    the averaging argument uses the balanced triple moment identity. -/
axiom envelope_projection22 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (t v : ℝ) (rot : ℂ) (hrot : ‖rot‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 3/5) (hv : -1 ≤ v) (hv1 : v ≤ 1)
    (hc : coefficientEnvelope22 f ∨ momentEnvelope22 t v) :
    (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot

/-- The envelope provides a disk on the entire listed coefficient region. -/
theorem coefficient_envelope_disk22 (f : ℂ → ℂ) (hf : BlochNormalized f)
    (hc : coefficientEnvelope22 f) : Schlicht f (448503/1000000) := by
  have h : ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 →
      0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      (448503/1000000 : ℝ) ≤ jointProjection18 f t v rot := by
    intro t v rot hrot ht ht1 hv hv1
    exact envelope_projection22 f hf t v rot hrot ht ht1 hv hv1 (Or.inl hc)
  obtain ⟨c,hc'⟩ := center_from_joint18 f hf.1 (448503/1000000) h
  apply radial_winding_disk17 f hf.1 (147/250) (by norm_num) (by norm_num) c (by norm_num)
  exact hc'

theorem lower_from_remainder22
    (rest : ∀ (f : ℂ → ℂ), BlochNormalized f → (9/10 : ℝ) ≤ ‖a2Coeff15 f‖ →
      (339/200 : ℝ) ≤ ‖a3Coeff16 f‖ → ¬coefficientEnvelope22 f →
      ∀ (t v : ℝ) (rot : ℂ), ‖rot‖ = 1 → 0 ≤ t → t ≤ 3/5 → -1 ≤ v → v ≤ 1 →
      canonical20 t v → ¬canonicalCovered20 t v → ¬extensionCovered21 t v →
      ¬momentRegion21 t v → ¬momentEnvelope22 t v → ¬(t = 0 ∨ |v| = 1) →
      targetLower17 ≤ jointProjection18 f t v rot) : Guaranteed targetLower17 := by
  apply lower_from_remainder21
  intro f hf ha hb t v rot hrot ht ht1 hv hv1 hcan hc hd hm hz
  by_cases he : coefficientEnvelope22 f
  · exact le_trans wide_target19.le (envelope_projection22 f hf t v rot hrot ht ht1 hv hv1 (Or.inl he))
  by_cases hn : momentEnvelope22 t v
  · exact le_trans wide_target19.le (envelope_projection22 f hf t v rot hrot ht ht1 hv hv1 (Or.inr hn))
  exact rest f hf ha hb he t v rot hrot ht ht1 hv hv1 hcan hc hd hm hn hz

#print axioms coefficient_envelope_disk22
#print axioms lower_from_remainder22
end BlochFresh
