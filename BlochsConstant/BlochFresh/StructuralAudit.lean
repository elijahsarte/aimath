module

public import BlochFresh.ContourCover
public import BlochFresh.VariationalEnergy
public import BlochFresh.AffineGeometry

@[expose] public section
namespace BlochFresh

-- Regression: the inverse construction recovers the identity map, with no
-- appeal to an assumed inverse-disk certificate.
example : Schlicht (fun z : ℂ => z) (1/2) := by
  apply schlicht_of_simpleFibers (U := unitDisk) (c := 0)
  · norm_num
  · exact Metric.isOpen_ball
  · exact Set.Subset.rfl
  · intro z hz
    exact analyticAt_id
  · intro w hw
    refine ⟨w, Metric.ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1) hw, rfl, ?_, ?_⟩
    · simp
    · intro x hx h
      exact h

-- A finite deformation has a smaller face radius, but not necessarily a
-- smaller normalized global Bloch cap.
example : faceRadiusSq 0 (1/2) = 1/4 := by
  norm_num [faceRadiusSq, centerY]

example : affineEnergy 0 1 3 4 = 25 := by
  norm_num [affineEnergy]

-- The retained energy may strictly improve the discarded-energy estimate.
example (E : ℝ) (h : ∀ s : ℝ, 0 ≤ E - 2*s*3 + s^2*2) : 9/2 ≤ E := by
  simpa only [show (3 : ℝ)^2 = 9 by norm_num] using
    BlochStructural.residual_energy E 3 2 (by norm_num) h

#print axioms schlicht_of_simpleFibers
#print axioms contour_certificate
#print axioms compact_certificate_cover
#print axioms guaranteed_of_finite_cover
#print axioms trial_energy
#print axioms galerkin_solved
#print axioms energy_upper_witness
#print axioms two_face_witness
end BlochFresh
