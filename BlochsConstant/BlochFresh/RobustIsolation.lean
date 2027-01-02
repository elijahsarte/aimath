module

public import BlochFresh.CompactDomain

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- The preimage search region can be determined using the prototype p and
its uniform approximation error, before the actual analytic function is known. -/
theorem prototype_preimage {f p : ℂ → ℂ} {z c : ℂ} {R e : ℝ}
    (he : ‖p z - f z‖ ≤ e) (hz : f z ∈ Metric.ball c R) :
    p z ∈ Metric.ball c (R+e) := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have ht := norm_add_le (p z-f z) (f z-c)
  have hid : (p z-f z)+(f z-c) = p z-c := by ring
  rw [hid] at ht
  linarith

/-- An entire coefficient neighborhood can be certified via a prototype.
Only the *possible target preimages* need secant and derivative tests. -/
theorem robust_isolating_certificate {f p : ℂ → ℂ} {U K : Set ℂ} {c : ℂ}
    {R e m δ : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hUK : U ⊆ K) (hK : IsCompact K)
    (hsub : U ⊆ unitDisk) (hcont : ContinuousOn f K)
    (hana : ∀ z ∈ U, AnalyticAt ℂ f z)
    (herr : ∀ z ∈ K, ‖p z-f z‖ ≤ e)
    (hboundary : ∀ z ∈ K, p z ∈ Metric.ball c (R+e) → z ∈ U)
    (hm : δ < m)
    (hder : ∀ z ∈ U, p z ∈ Metric.ball c (R+e) →
      m ≤ ‖deriv p z‖)
    (hdererr : ∀ z ∈ U, p z ∈ Metric.ball c (R+e) →
      ‖deriv p z-deriv f z‖ ≤ δ)
    (hsec : ∀ x ∈ U, ∀ y ∈ U, p x ∈ Metric.ball c (R+e) →
      p y ∈ Metric.ball c (R+e) → m*‖x-y‖ ≤ ‖p x-p y‖)
    (hsecerr : ∀ x ∈ U, ∀ y ∈ U, p x ∈ Metric.ball c (R+e) →
      p y ∈ Metric.ball c (R+e) →
      ‖(p x-p y)-(f x-f y)‖ ≤ δ*‖x-y‖)
    (hseed : ∃ z ∈ U, ‖p z-c‖+e < R) : Schlicht f R := by
  have hp : ∀ z ∈ K, f z ∈ Metric.ball c R → p z ∈ Metric.ball c (R+e) :=
    fun z hz hfz => prototype_preimage (herr z hz) hfz
  apply schlicht_of_isolating_domain hR hU hUK hK hsub hcont hana
  · intro z hz hfz
    exact hboundary z hz (hp z hz hfz)
  · intro z hz hfz hzero
    have hz' := hp z (hUK hz) hfz
    have h := hdererr z hz hz'
    rw [hzero, sub_zero] at h
    linarith [hder z hz hz']
  · intro x hx y hy heq
    by_contra hne
    have hx' := hp x (hUK hx.1) hx.2
    have hy' := hp y (hUK hy.1) hy.2
    have h := hsecerr x hx.1 y hy.1 hx' hy'
    rw [heq, sub_self, sub_zero] at h
    have hs := hsec x hx.1 y hy.1 hx' hy'
    have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt := mul_lt_mul_of_pos_right hm hn
    linarith
  · obtain ⟨z, hz, hseed⟩ := hseed
    refine ⟨z, hz, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h := norm_add_le (f z-p z) (p z-c)
    have hid : (f z-p z)+(p z-c) = f z-c := by ring
    rw [hid, norm_sub_rev (f z) (p z)] at h
    linarith [herr z (hUK hz)]

#print axioms prototype_preimage
#print axioms robust_isolating_certificate
end BlochFresh
