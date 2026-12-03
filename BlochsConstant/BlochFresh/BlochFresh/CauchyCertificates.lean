module

public import BlochFresh.RobustIsolation
public import BlochFresh.HyperbolicReduction

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- A uniform derivative bound on each smaller closed disk. -/
theorem normalized_derivative_bound {f : ℂ → ℂ} (hf : BlochNormalized f)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) s) : ‖deriv f z‖ ≤ 1/(1-s^2) := by
  have hzs : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzu : z ∈ unitDisk := by
    simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hzs hs1
  have hp : 0 < 1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs1) (show 0 < 1+s by linarith)]
  have hsq : ‖z‖^2 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hzs) (show 0 ≤ s+‖z‖ by positivity)]
  apply (le_div_iff₀ hp).mpr
  calc
    ‖deriv f z‖*(1-s^2) ≤ ‖deriv f z‖*(1-‖z‖^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ ≤ 1 := by rw [mul_comm]; exact hf.2 z hzu

theorem normalized_secant_bound {f : ℂ → ℂ} (hf : BlochNormalized f)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) {x y : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) s) (hy : y ∈ Metric.closedBall (0 : ℂ) s) :
    ‖f x-f y‖ ≤ (1/(1-s^2))*‖x-y‖ := by
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) s, DifferentiableAt ℂ f z := by
    intro z hz
    have hzs : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzu : z ∈ unitDisk := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hzs hs1
    exact (hf.1.1 z hzu).differentiableAt (Metric.isOpen_ball.mem_nhds hzu)
  exact Convex.norm_image_sub_le_of_norm_deriv_le hd
    (fun z hz => normalized_derivative_bound hf hs hs1 hz) (convex_closedBall 0 s) hy hx

/-- Upgrade value errors on a larger disk to derivative errors on the smaller
    disk, using the actual Cauchy estimate, not a certificate assumption. -/
theorem cauchy_derivative_error {f p : ℂ → ℂ} {s t e : ℝ}
    (hst : s < t) (ht : t < 1) (hf : DifferentiableOn ℂ f unitDisk)
    (hp : DifferentiableOn ℂ p unitDisk)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖p z-f z‖ ≤ e)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) s) :
    ‖deriv p z-deriv f z‖ ≤ e/(t-s) := by
  have hzs : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsub : Metric.closedBall z (t-s) ⊆ Metric.closedBall (0 : ℂ) t := by
    intro w hw
    have hwz : ‖w-z‖ ≤ t-s := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h := norm_add_le (w-z) z
    have heq : w-z+z = w := by ring
    rw [heq] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have htu : Metric.closedBall (0 : ℂ) t ⊆ unitDisk := by
    intro w hw
    have hw' : ‖w‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hw' ht
  have hzu : z ∈ unitDisk := by
    simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hzs (lt_trans hst ht)
  have hd : DiffContOnCl ℂ (fun w => p w-f w) (Metric.ball z (t-s)) :=
    (hp.sub hf).diffContOnCl_ball (hsub.trans htu)
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hst) hd
    (fun w hw => he w (hsub (Metric.sphere_subset_closedBall hw)))
  have hD := ((hp z hzu).differentiableAt (Metric.isOpen_ball.mem_nhds hzu)).hasDerivAt.sub
    ((hf z hzu).differentiableAt (Metric.isOpen_ball.mem_nhds hzu)).hasDerivAt
  change ‖deriv (p - f) z‖ ≤ e / (t - s) at hb
  rwa [hD.deriv] at hb

/-- A single value approximation controls every secant on the smaller disk. -/
theorem cauchy_secant_error {f p : ℂ → ℂ} {s t e : ℝ}
    (hst : s < t) (ht : t < 1) (hf : DifferentiableOn ℂ f unitDisk)
    (hp : DifferentiableOn ℂ p unitDisk)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖p z-f z‖ ≤ e)
    {x y : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) s)
    (hy : y ∈ Metric.closedBall (0 : ℂ) s) :
    ‖(p x-p y)-(f x-f y)‖ ≤ (e/(t-s))*‖x-y‖ := by
  have hzu : ∀ z ∈ Metric.closedBall (0 : ℂ) s, z ∈ unitDisk := by
    intro z hz
    have hzs : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hzs (lt_trans hst ht)
  have hD : ∀ z ∈ Metric.closedBall (0 : ℂ) s,
      HasDerivAt (fun w => p w-f w) (deriv p z-deriv f z) z := by
    intro z hz
    exact ((hp z (hzu z hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hzu z hz))).hasDerivAt.sub
      ((hf z (hzu z hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hzu z hz))).hasDerivAt
  have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) s, ‖deriv (fun w => p w-f w) z‖ ≤ e/(t-s) := by
    intro z hz
    rw [(hD z hz).deriv]
    exact cauchy_derivative_error hst ht hf hp he hz
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hD z hz).differentiableAt)
    hbound (convex_closedBall 0 s) hy hx
  have heq : (p x-f x)-(p y-f y) = (p x-p y)-(f x-f y) := by ring
  rwa [heq] at h

/-- The numerical certificate now needs only uniform value error, the
    prototype geometry, and a strict margin. The two analytic error
    hypotheses of the earlier isolation theorem are discharged here. -/
theorem isolation_from_value_error {f p : ℂ → ℂ} {U K : Set ℂ} {c : ℂ}
    {R e m s t : ℝ} (hR : 0 < R) (hst : s < t) (ht : t < 1)
    (hf : DifferentiableOn ℂ f unitDisk) (hp : DifferentiableOn ℂ p unitDisk)
    (hU : IsOpen U) (hUK : U ⊆ K) (hK : IsCompact K)
    (hKs : K ⊆ Metric.closedBall (0 : ℂ) s)
    (hana : ∀ z ∈ U, AnalyticAt ℂ f z)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖p z-f z‖ ≤ e)
    (hboundary : ∀ z ∈ K, p z ∈ Metric.ball c (R+e) → z ∈ U)
    (hm : e/(t-s) < m)
    (hder : ∀ z ∈ U, p z ∈ Metric.ball c (R+e) → m ≤ ‖deriv p z‖)
    (hsec : ∀ x ∈ U, ∀ y ∈ U, p x ∈ Metric.ball c (R+e) →
      p y ∈ Metric.ball c (R+e) → m*‖x-y‖ ≤ ‖p x-p y‖)
    (hseed : ∃ z ∈ U, ‖p z-c‖+e < R) : Schlicht f R := by
  have hsu : Metric.closedBall (0 : ℂ) s ⊆ unitDisk := by
    intro z hz
    have hzs : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hzs (lt_trans hst ht)
  apply robust_isolating_certificate hR hU hUK hK (hUK.trans (hKs.trans hsu))
    (hf.continuousOn.mono (hKs.trans hsu)) hana
    (fun z hz => he z ((Metric.closedBall_subset_closedBall hst.le) (hKs hz))) hboundary hm hder
  · intro z hz _
    exact cauchy_derivative_error hst ht hf hp he (hKs (hUK hz))
  · exact hsec
  · intro x hx y hy _ _
    exact cauchy_secant_error hst ht hf hp he (hKs (hUK hx)) (hKs (hUK hy))
  · exact hseed

/-- Rigorous promotion of finitely many sample errors to a uniform error.
    Both functions have analytic Lipschitz bounds, and the grid must cover
    the entire closed disk, not merely its interior sample points. -/
theorem sampled_normalized_error {f p : ℂ → ℂ} (hf : BlochNormalized f) (hp : BlochNormalized p)
    {s η ε : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (S : Finset ℂ) (hS : ∀ w ∈ S, w ∈ Metric.closedBall (0 : ℂ) s)
    (hcover : ∀ z ∈ Metric.closedBall (0 : ℂ) s, ∃ w ∈ S, ‖z-w‖ ≤ η)
    (herr : ∀ w ∈ S, ‖p w-f w‖ ≤ ε) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) s) :
    ‖p z-f z‖ ≤ ε+2*(1/(1-s^2))*η := by
  obtain ⟨w, hw, hzw⟩ := hcover z hz
  have hp' := normalized_secant_bound hp hs hs1 hz (hS w hw)
  have hf' := normalized_secant_bound hf hs hs1 hz (hS w hw)
  have hM : 0 ≤ 1/(1-s^2) := by
    apply div_nonneg (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (show 0 ≤ 1+s by linarith)]
  have hh := mul_le_mul_of_nonneg_left hzw hM
  have h₁ := norm_add_le (p z-p w) (p w-f w)
  have h₂ := norm_add_le ((p z-p w)+(p w-f w)) (f w-f z)
  have heq : (p z-p w)+(p w-f w)+(f w-f z) = p z-f z := by ring
  rw [heq, norm_sub_rev (f w) (f z)] at h₂
  linarith [herr w hw]

#print axioms normalized_derivative_bound
#print axioms normalized_secant_bound
#print axioms cauchy_derivative_error
#print axioms cauchy_secant_error
#print axioms isolation_from_value_error
#print axioms sampled_normalized_error
end BlochFresh
