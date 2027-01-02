module

public import BlochFresh.FactorCharts20

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Two face maps that agree on their common edge vector agree along the
    whole edge when their translations agree at the starting vertex. -/
theorem translated_edge_agreement21 (A B : ℂ →ₗ[ℝ] ℂ) (a b e : ℂ)
    (he : A e = B e) (hv : a = b) (s : ℝ) :
    a + A (s • e) = b + B (s • e) := by
  simp only [map_smul, he, hv]

/-- The edge displacement of a shear is unchanged when only the shear
    coefficient parallel to that edge varies. -/
theorem shear_edge_independent21 (A S : ℂ →ₗ[ℝ] ℂ) (e : ℂ)
    (hS : S e = 0) (p q : ℝ) :
    A e + p • S e = A e + q • S e := by
  simp [hS]

/-- A linear face map gives a closed displacement cochain on its boundary.
    Together with edge agreement, this is the local compatibility condition
    for integrating a displacement field on a triangulation. -/
theorem triangle_cycle21 (A : ℂ →ₗ[ℝ] ℂ) (a b c : ℂ) :
    A (b-a) + A (c-b) + A (a-c) = 0 := by
  simp only [map_sub]
  abel

/-- Transport an original continuous face inverse by an inverse affine
    target chart. The original and deformed face data remain explicit. -/
theorem affine_chart_transport21 {F G A B h : ℂ → ℂ} {T U : Set ℂ} {z : ℂ}
    (hB : ContinuousOn B U) (hmap : Set.MapsTo B U T)
    (hh : ContinuousOn h T) (hm : Set.MapsTo h T unitDisk)
    (hi : ∀ y ∈ T, F (h y) = y)
    (hf : ∀ y ∈ T, G (h y) = A (F (h y)))
    (hAB : ∀ y ∈ U, A (B y) = y)
    (hs : h (B (G z)) = z) :
    ContinuousOn (h ∘ B) U ∧ Set.MapsTo (h ∘ B) U unitDisk ∧
    (∀ y ∈ U, G ((h ∘ B) y) = y) ∧ (h ∘ B) (G z) = z := by
  refine ⟨hh.comp hB hmap, hm.comp hmap, ?_, hs⟩
  intro y hy
  exact (hf (B y) (hmap hy)).trans ((congrArg A (hi (B y) (hmap hy))).trans (hAB y hy))

#print axioms translated_edge_agreement21
#print axioms shear_edge_independent21
#print axioms triangle_cycle21
#print axioms affine_chart_transport21
end BlochFresh
