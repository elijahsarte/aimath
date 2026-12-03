module

public import BlochFresh.BranchingUpper17

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Two distinct source-sheet sequences approaching the same vertex and
    mapping to the same target ray prove branching without a derivative. -/
theorem branching_of_sequences18 (f : ℂ → ℂ) (z : ℂ) (p q : ℕ → ℂ)
    (hp : Tendsto p atTop (𝓝 z)) (hq : Tendsto q atTop (𝓝 z))
    (hne : ∀ n, p n ≠ q n) (he : ∀ n, f (p n) = f (q n)) : LocalBranching17 f z := by
  intro U hU
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (hp.eventually hU)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hq.eventually hU)
  exact ⟨p (max m n), hm _ (le_max_left _ _), q (max m n), hn _ (le_max_right _ _),
    hne _, he _⟩

/-- The two sequence certificates suffice for the holomorphic critical vertex. -/
theorem critical_of_shared_ray18 (f : ℂ → ℂ) (z : ℂ) (p q : ℕ → ℂ)
    (hf : DifferentiableOn ℂ f unitDisk) (hz : z ∈ unitDisk)
    (hp : Tendsto p atTop (𝓝 z)) (hq : Tendsto q atTop (𝓝 z))
    (hne : ∀ n, p n ≠ q n) (he : ∀ n, f (p n) = f (q n)) : deriv f z = 0 :=
  critical_of_local_branching17 hf hz (branching_of_sequences18 f z p q hp hq hne he)

/-- Strict positivity and a sum less than three imply that scaling both
    barycentric coordinates along the common ray gives interior points.
    The finite 162-wedge calculation checks these exact premises. -/
theorem scaled_ray_interior18 (a b s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < 3) (hs : 0 < s) (hs1 : s ≤ 1/3) :
    0 < s*a ∧ 0 < s*b ∧ s*a+s*b < 1 := by
  refine ⟨mul_pos hs ha, mul_pos hs hb, ?_⟩
  have h₁ := mul_lt_mul_of_pos_left hab hs
  rw [mul_add] at h₁
  linarith

#print axioms branching_of_sequences18
#print axioms critical_of_shared_ray18
#print axioms scaled_ray_interior18
end BlochFresh
