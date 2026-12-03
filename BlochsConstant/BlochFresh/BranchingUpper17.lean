module

public import BlochFresh.LocalShearBridge16

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Local topological branching, stated without derivative information. -/
def LocalBranching17 (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ U : Set ℂ, U ∈ 𝓝 z → ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ f a = f b

/-- The inverse function theorem excludes branching at a regular point. -/
theorem critical_of_local_branching17 {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f unitDisk) (hz : z ∈ unitDisk)
    (hb : LocalBranching17 f z) : deriv f z = 0 := by
  by_contra hne
  have hd := (hf.analyticAt (Metric.isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have hl := hd.eventually_left_inverse hne
  obtain ⟨a,ha,b,hb',hab,he⟩ := hb _ hl
  change _ = a at ha
  change _ = b at hb'
  rw [he] at ha
  exact hab (ha.symm.trans hb')

/-- The analytic branch-vertex obligations in the three-axis construction
    may be replaced by local topological branching of the factored map. -/
theorem cap_from_branching_faces17 {f : ℂ → ℂ} (hf : Normalized f)
    {cap : ℝ} (hcap : 0 ≤ cap)
    (faces : ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (a b c o : ℂ) (u v : ℝ),
      Convex ℝ T ∧ f z ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ f z = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
      dist o a ≤ cap ∧ dist o b ≤ cap ∧ dist o c ≤ cap ∧ ContinuousOn h T ∧
      (∀ y ∈ T, f (h y) = y) ∧ h (f z) = z ∧
      MapsTo h T unitDisk ∧ LocalBranching17 f (h a) ∧
      LocalBranching17 f (h b) ∧ LocalBranching17 f (h c)) : RadiusCap f cap := by
  apply radius_cap_from_triangular_faces hf.1 hcap
  intro z hz
  obtain ⟨T,h,a,b,c,o,u,v,hT,hfz,ha,hb,hc,hu,hv,huv,he,hoa,hob,hoc,hh,hi,hs,hm,ba,bb,bc⟩ := faces z hz
  exact ⟨T,h,a,b,c,o,u,v,hT,hfz,ha,hb,hc,hu,hv,huv,he,hoa,hob,hoc,hh,hi,hs,
    critical_of_local_branching17 hf.1 (hm ha) ba,
    critical_of_local_branching17 hf.1 (hm hb) bb,
    critical_of_local_branching17 hf.1 (hm hc) bc⟩

/-- Branching is preserved under the local source reparametrization used
    in Stoilow factorization. Only a continuous chart and an eventual left
    inverse are needed; no extension of the chart outside the disk. -/
theorem branching_transfer17 (f g K L : ℂ → ℂ) (z : ℂ)
    (hK : ContinuousAt K z)
    (hfact : ∀ᶠ x in 𝓝 z, g (K x) = f x ∧ L (K x) = x)
    (hb : LocalBranching17 f z) : LocalBranching17 g (K z) := by
  intro U hU
  have hpre : ∀ᶠ x in 𝓝 z, K x ∈ U := hK.eventually hU
  have hgood : ∀ᶠ x in 𝓝 z, K x ∈ U ∧ g (K x) = f x ∧ L (K x) = x := by
    filter_upwards [hpre,hfact] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨a,ha,b,hb',hab,he⟩ := hb _ hgood
  change K a ∈ U ∧ g (K a) = f a ∧ L (K a) = a at ha
  change K b ∈ U ∧ g (K b) = f b ∧ L (K b) = b at hb'
  refine ⟨K a,ha.1,K b,hb'.1,?_,ha.2.1.trans (he.trans hb'.2.1.symm)⟩
  intro h
  exact hab (ha.2.2.symm.trans ((congrArg L h).trans hb'.2.2))

#print axioms critical_of_local_branching17
#print axioms cap_from_branching_faces17
#print axioms branching_transfer17
end BlochFresh
