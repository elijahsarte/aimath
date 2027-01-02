module

public import BlochFresh.ContourInverse

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- A relatively compact isolating domain gives a target disk without a
winding integral or global derivative positivity. Critical points outside the
preimage of the target disk are allowed, as are collisions outside that set. -/
theorem schlicht_of_isolating_domain {f : ℂ → ℂ} {U K : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hUK : U ⊆ K) (hK : IsCompact K)
    (hsub : U ⊆ unitDisk) (hcont : ContinuousOn f K)
    (hana : ∀ z ∈ U, AnalyticAt ℂ f z)
    (hboundary : ∀ z ∈ K, f z ∈ Metric.ball c R → z ∈ U)
    (hregular : ∀ z ∈ U, f z ∈ Metric.ball c R → deriv f z ≠ 0)
    (hinj : Set.InjOn f (U ∩ f ⁻¹' Metric.ball c R))
    (hseed : ∃ z ∈ U, f z ∈ Metric.ball c R) : Schlicht f R := by
  let D := Metric.ball c R
  let V := U ∩ f ⁻¹' D
  let W := f '' V
  have hWopen : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨z, hz, rfl⟩
    have hd : HasStrictDerivAt f (deriv f z) z := (hana z hz.1).hasStrictDerivAt
    have hu : ∀ᶠ x in 𝓝 z, x ∈ U := hU.mem_nhds hz.1
    have hv : ∀ᶠ x in 𝓝 z, f x ∈ D :=
      hd.hasDerivAt.continuousAt (Metric.isOpen_ball.mem_nhds hz.2)
    rw [← hd.map_nhds_eq (hregular z hz.1 hz.2)]
    change ∀ᶠ x in 𝓝 z, f x ∈ W
    filter_upwards [hu, hv] with x hx hfx
    exact ⟨x, ⟨hx, hfx⟩, rfl⟩
  have hWK : W ⊆ f '' K := by
    rintro w ⟨z, hz, rfl⟩
    exact ⟨z, hUK hz.1, rfl⟩
  have hcl : IsClosed (f '' K) := (hK.image_of_continuousOn hcont).isClosed
  have hlim : closure W ∩ D ⊆ W := by
    intro w hw
    have hwK : w ∈ f '' K := closure_minimal hWK hcl hw.1
    obtain ⟨z, hz, rfl⟩ := hwK
    exact ⟨z, ⟨hboundary z hz hw.2, hw.2⟩, rfl⟩
  have hnon : (D ∩ W).Nonempty := by
    obtain ⟨z, hz, hfz⟩ := hseed
    exact ⟨f z, hfz, ⟨z, ⟨hz, hfz⟩, rfl⟩⟩
  have hpre : IsPreconnected D := (convex_ball c R).isPreconnected
  have hcover : D ⊆ W := hpre.subset_of_closure_inter_subset hWopen hnon hlim
  apply schlicht_of_simpleFibers hR hU hsub hana
  intro w hw
  obtain ⟨z, hz, hfz⟩ := hcover hw
  refine ⟨z, hz.1, hfz, hregular z hz.1 hz.2, ?_⟩
  intro x hx hfx
  apply hinj (show x ∈ V from ⟨hx, by change f x ∈ D; rw [hfx]; exact hw⟩) hz
  exact hfx.trans hfz.symm

#print axioms schlicht_of_isolating_domain
end BlochFresh
