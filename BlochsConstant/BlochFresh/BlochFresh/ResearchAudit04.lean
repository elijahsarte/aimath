module

public import BlochFresh.RobustIsolation
public import BlochFresh.BranchBarriers
public import BlochFresh.EnergyIntervals

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- Exercise the new compact-domain proof with an explicit compact set. -/
example : Schlicht (fun z : ℂ => z) (1/2) := by
  apply schlicht_of_isolating_domain (U := Metric.ball 0 (3/4))
    (K := Metric.closedBall 0 (3/4)) (c := 0)
  · norm_num
  · exact Metric.isOpen_ball
  · exact Metric.ball_subset_closedBall
  · exact isCompact_closedBall _ _
  · exact Metric.ball_subset_ball (by norm_num)
  · exact continuous_id.continuousOn
  · intro z hz
    exact analyticAt_id
  · intro z hz h
    exact Metric.ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 3/4) h
  · intro z hz h
    simp
  · intro x hx y hy h
    exact h
  · refine ⟨0, ?_, ?_⟩
    · norm_num [Metric.mem_ball]
    · norm_num [Metric.mem_ball]

/-- An actual completely ramified value of a quadratic, not an assumed cap. -/
example : BranchBarrier (fun z : ℂ => z + z^2) (-1/4) := by
  intro z hz hf
  have hsq : (z + 1/2)^2 = 0 := by linear_combination hf
  have hroot : z + 1/2 = 0 := by simpa [pow_two] using hsq
  have hd := ((hasDerivAt_id z).add ((hasDerivAt_id z).pow 2)).deriv
  have hz0 : z = -(1 : ℂ) / 2 := by linear_combination hroot
  change deriv ((id : ℂ → ℂ) + id ^ 2) z = 0
  rw [hd, hz0]
  norm_num [id]

#print axioms schlicht_of_isolating_domain
#print axioms robust_isolating_certificate
#print axioms inverse_avoids_barrier
#print axioms barrier_net_witness
#print axioms interval_energy_witness
#print axioms two_mode_gain
end BlochFresh
