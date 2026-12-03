module

public import BlochFresh.UpperRefinement29

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Classical local holomorphic univalence criterion. A nonconstant analytic
    germ with vanishing first derivative has local multiplicity at least two,
    so cannot be one-to-one on a neighborhood. See RESEARCH30.md. -/
axiom holomorphic_univalent_regular30 {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H z) (U : Set ℂ) (hU : U ∈ 𝓝 z)
    (hi : Set.InjOn H U) : deriv H z ≠ 0

/-- At an undeformed regular center of a topological factorization, the
    holomorphic factor is locally injective, even before differentiability
    of the change of coordinates has been established. -/
theorem factor_regular30 {F H K L : ℂ → ℂ} {c : ℂ}
    (hF : HasStrictDerivAt F c 0) (hc : c ≠ 0)
    (hH : AnalyticAt ℂ H 0) (hL0 : L 0 = 0) (hL : ContinuousAt L 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z)
    (hinv : ∀ᶠ w in 𝓝 (0 : ℂ), K (L w) = w) : deriv H 0 ≠ 0 := by
  let P := HasStrictDerivAt.localInverse F c 0 hF hc
  have hleft : ∀ᶠ z in 𝓝 (0 : ℂ), P (F z) = z := hF.eventually_left_inverse hc
  have ht : Tendsto L (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hL' : Tendsto L (𝓝 (0 : ℂ)) (𝓝 (L 0)) := hL
    simpa only [hL0] using hL'
  let U : Set ℂ := {w | P (H w) = L w ∧ K (L w) = w}
  have hU : U ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [ht.eventually hleft, ht.eventually he, hinv] with w h1 h2 h3
    change P (H w) = L w ∧ K (L w) = w
    change P (F (L w)) = L w at h1
    change H (K (L w)) = F (L w) at h2
    rw [h3] at h2
    exact ⟨(congrArg P h2).trans h1,h3⟩
  apply holomorphic_univalent_regular30 hH U hU
  intro x hx y hy hxy
  change P (H x) = L x ∧ K (L x) = x at hx
  change P (H y) = L y ∧ K (L y) = y at hy
  have h : L x = L y := hx.1.symm.trans ((congrArg P hxy).trans hy.1)
  exact hx.2.symm.trans ((congrArg K h).trans hy.2)

/-- Derive the complex derivative of the topological change of coordinates
    from the two holomorphic maps, rather than assuming conformality of K. -/
theorem factor_derivative30 {F H K L : ℂ → ℂ} {c : ℂ}
    (hF : HasStrictDerivAt F c 0) (hc : c ≠ 0)
    (hH : AnalyticAt ℂ H 0) (hK0 : K 0 = 0) (hK : ContinuousAt K 0)
    (hL0 : L 0 = 0) (hL : ContinuousAt L 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z)
    (hinv : ∀ᶠ w in 𝓝 (0 : ℂ), K (L w) = w) :
    deriv H 0 ≠ 0 ∧ HasDerivAt K ((deriv H 0)⁻¹*c) 0 := by
  have ha := factor_regular30 hF hc hH hL0 hL he hinv
  have hd : HasStrictDerivAt H (deriv H 0) 0 := hH.hasStrictDerivAt
  let P := HasStrictDerivAt.localInverse H (deriv H 0) 0 hd ha
  have h0 : H 0 = F 0 := by
    have h : H (K 0) = F 0 := mem_of_mem_nhds he
    simpa only [hK0] using h
  have hp : HasDerivAt P (deriv H 0)⁻¹ (F 0) := by
    rw [← h0]
    exact (hd.to_localInverse ha).hasDerivAt
  have hcomp := hp.comp 0 hF.hasDerivAt
  have ht : Tendsto K (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hK' : Tendsto K (𝓝 (0 : ℂ)) (𝓝 (K 0)) := hK
    simpa only [hK0] using hK'
  have hl : ∀ᶠ w in 𝓝 (0 : ℂ), P (H w) = w := hd.eventually_left_inverse ha
  have heq : (P ∘ F) =ᶠ[𝓝 (0 : ℂ)] K := by
    filter_upwards [he, ht.eventually hl] with z hz hz'
    change P (F z) = K z
    rw [← hz]
    exact hz'
  exact ⟨ha, hcomp.congr_of_eventuallyEq heq.symm⟩

/-- Tie the Green normalization directly to the topological factor and the
    original regular center. No derivative hypothesis on K is needed. -/
theorem factor_green_log30 {F H K L : ℂ → ℂ} {c : ℂ}
    (hF : HasStrictDerivAt F c 0) (hc : c ≠ 0)
    (hH : AnalyticAt ℂ H 0) (hK0 : K 0 = 0) (hK : ContinuousAt K 0)
    (hL0 : L 0 = 0) (hL : ContinuousAt L 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z)
    (hinv : ∀ᶠ w in 𝓝 (0 : ℂ), K (L w) = w) :
    deriv K 0 ≠ 0 ∧ Real.log (‖deriv H 0‖/‖c‖) = -Real.log ‖deriv K 0‖ := by
  obtain ⟨ha,hb⟩ := factor_derivative30 hF hc hH hK0 hK hL0 hL he hinv
  have hn : (deriv H 0)⁻¹*c ≠ 0 := mul_ne_zero (inv_ne_zero ha) hc
  refine ⟨?_,?_⟩
  · rw [hb.deriv]
    exact hn
  · rw [hb.deriv]
    exact central_factor_log25 hK0 hb hH.hasStrictDerivAt.hasDerivAt hF.hasDerivAt he hn hc

#print axioms factor_regular30
#print axioms factor_derivative30
#print axioms factor_green_log30
end BlochFresh
