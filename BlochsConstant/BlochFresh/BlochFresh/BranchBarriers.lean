module

public import BlochFresh.Core

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- A target value is a barrier if it has no regular preimage in the disk.
This includes omitted values, but also completely ramified values. -/
def BranchBarrier (f : ℂ → ℂ) (w : ℂ) : Prop :=
  ∀ z ∈ unitDisk, f z = w → deriv f z = 0

/-- The chain rule rules out a holomorphic right inverse at a barrier. -/
theorem inverse_avoids_barrier {f g : ℂ → ℂ} {c w : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk)
    (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (hm : MapsTo g (Metric.ball c r) unitDisk)
    (hi : ∀ y ∈ Metric.ball c r, f (g y) = y)
    (hw : w ∈ Metric.ball c r) (hb : BranchBarrier f w) : False := by
  have hz := hm hw
  have hfd : HasDerivAt f (deriv f (g w)) (g w) :=
    ((hf (g w) hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hgd : HasDerivAt g (deriv g w) w :=
    ((hg w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hcomp : HasDerivAt (fun y => f (g y)) (deriv f (g w) * deriv g w) w :=
    hfd.comp w hgd
  have he : (fun y => f (g y)) =ᶠ[𝓝 w] (fun y => y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    exact hi y hy
  have hd := he.deriv_eq
  rw [hcomp.deriv, hb (g w) hz (hi w hw)] at hd
  simp at hd

/-- A covering net of completely ramified or omitted target values proves an
actual radius cap for every inverse branch, not only a selected center. -/
theorem barrier_net_cap {f : ℂ → ℂ} {U : ℝ} (hf : DifferentiableOn ℂ f unitDisk)
    (net : ∀ c : ℂ, ∃ w : ℂ, BranchBarrier f w ∧ dist w c ≤ U) : RadiusCap f U := by
  intro r hr
  obtain ⟨_, c, g, hg, hm, hi⟩ := hr
  by_contra! h
  obtain ⟨w, hb, hw⟩ := net c
  exact inverse_avoids_barrier hf hg hm hi (Metric.mem_ball.mpr (lt_of_le_of_lt hw h)) hb

theorem barrier_net_witness {f : ℂ → ℂ} {U : ℝ} (hf : Normalized f)
    (net : ∀ c : ℂ, ∃ w : ℂ, BranchBarrier f w ∧ dist w c ≤ U) : UpperWitness U :=
  ⟨f, hf, barrier_net_cap hf.1 net⟩

#print axioms inverse_avoids_barrier
#print axioms barrier_net_cap
#print axioms barrier_net_witness
end BlochFresh
