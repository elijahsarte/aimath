module

public import BlochFresh.CauchyCertificates

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- A map close to an affine map on a larger disk has an inverse disk on the
    smaller disk. Both geometric tests are discharged by the affine formula. -/
theorem affine_inverse_certificate {H : ℂ → ℂ} {c : ℂ} {d R e s t : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hd : 0 < d)
    (hR : 0 < R) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖c+(d : ℂ)*z-H z‖ ≤ e)
    (hseed : e < R) (hmargin : R+e ≤ d*s) (hder : e/(t-s) < d) :
    Schlicht H R := by
  let p : ℂ → ℂ := fun z => c+(d : ℂ)*z
  have hpD : ∀ z, HasDerivAt p (d : ℂ) z := by
    intro z
    simpa [p] using ((hasDerivAt_id z).const_mul (d : ℂ)).const_add c
  have hp : DifferentiableOn ℂ p unitDisk := fun z _ =>
    (hpD z).differentiableAt.differentiableWithinAt
  have hsub : Metric.ball (0 : ℂ) s ⊆ unitDisk := by
    intro z hz
    exact Metric.ball_subset_ball (le_of_lt (lt_trans hst ht)) hz
  apply isolation_from_value_error (p := p) (U := Metric.ball (0 : ℂ) s)
    (K := Metric.closedBall (0 : ℂ) s) (c := c) (m := d)
    hR hst ht hH hp Metric.isOpen_ball Metric.ball_subset_closedBall
    (isCompact_closedBall _ _) Subset.rfl
  · intro z hz
    exact hH.analyticAt (Metric.isOpen_ball.mem_nhds (hsub hz))
  · exact he
  · intro z _ hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have heq : p z-c = (d : ℂ)*z := by dsimp [p]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at hz
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! hbad
    have hle : d*s ≤ d*‖z‖ := mul_le_mul_of_nonneg_left hbad hd.le
    exact (not_lt_of_ge hle) (lt_of_lt_of_le hz hmargin)
  · exact hder
  · intro z _ _
    rw [(hpD z).deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  · intro x _ y _ _ _
    have heq : p x-p y = (d : ℂ)*(x-y) := by dsimp [p]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  · refine ⟨0, Metric.mem_ball_self hs, ?_⟩
    simpa [p] using hseed

/-- Pull a perturbation back along any already known inverse branch. This
    avoids derivative and secant tests on the original, possibly very
    nonconvex source region. Only a uniform value error on the chart is needed. -/
theorem inverse_patch_stable {f p g : ℂ → ℂ} {c : ℂ} {d R e s t : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk) (hd : 0 < d)
    (hg : DifferentiableOn ℂ g (Metric.ball c d))
    (hm : MapsTo g (Metric.ball c d) unitDisk)
    (hi : ∀ w ∈ Metric.ball c d, p (g w) = w)
    (hR : 0 < R) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) t,
      ‖p (g (c+(d : ℂ)*z))-f (g (c+(d : ℂ)*z))‖ ≤ e)
    (hseed : e < R) (hmargin : R+e ≤ d*s) (hder : e/(t-s) < d) :
    Schlicht f R := by
  let A : ℂ → ℂ := fun z => c+(d : ℂ)*z
  let T : ℂ → ℂ := fun z => g (A z)
  let H : ℂ → ℂ := fun z => f (T z)
  have hA : Differentiable ℂ A := by dsimp [A]; fun_prop
  have hmap : MapsTo A unitDisk (Metric.ball c d) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : A z-c = (d : ℂ)*z := by dsimp [A]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hz' hd
  have hT : DifferentiableOn ℂ T unitDisk := hg.comp hA.differentiableOn hmap
  have hmT : MapsTo T unitDisk unitDisk := fun z hz => hm (hmap hz)
  have hH : DifferentiableOn ℂ H unitDisk := hf.comp hT hmT
  have hval : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖c+(d : ℂ)*z-H z‖ ≤ e := by
    intro z hz
    have hz' : z ∈ unitDisk := by
      have hn : ‖z‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hn ht
    have hh := he z hz
    change ‖p (g (A z))-H z‖ ≤ e at hh
    rw [hi _ (hmap hz')] at hh
    exact hh
  have hc := affine_inverse_certificate hH hd hR hs hst ht hval hseed hmargin hder
  exact schlicht_transfer_similarity (f := f) (F := H) (T := T) (b := 0) (d := 1)
    hT hmT (fun z _ => by simp [H]) (by norm_num) hR (by simp) hc

/-- Explicit feasible chart parameters for every strict loss in radius.
    The perturbation tolerance is positive even for arbitrarily small loss. -/
theorem inverse_patch_parameters {R d : ℝ} (hR : 0 < R) (hRd : R < d) :
    ∃ s t e : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ 0 < e ∧ e < R ∧
      R+e ≤ d*s ∧ e/(t-s) < d := by
  have hd : 0 < d := lt_trans hR hRd
  have hq : R/d < 1 := (div_lt_iff₀ hd).mpr (by simpa using hRd)
  obtain ⟨s,hs,hs1⟩ := exists_between hq
  obtain ⟨t,hst,ht⟩ := exists_between hs1
  have hs0 : 0 < s := lt_trans (div_pos hR hd) hs
  have hRs : R < d*s := by simpa [mul_comm] using (div_lt_iff₀ hd).mp hs
  let e := min (R/2) (min ((d*s-R)/2) (d*(t-s)/2))
  have he : 0 < e := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  have heR : e ≤ R/2 := min_le_left _ _
  have heS : e ≤ (d*s-R)/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have heD : e ≤ d*(t-s)/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨s,t,e,hs0,hst,ht,he,by linarith,by linarith,?_⟩
  apply (div_lt_iff₀ (sub_pos.mpr hst)).mpr
  linarith [mul_pos hd (sub_pos.mpr hst)]

/-- Strict inverse radii persist in a compact-open neighborhood of any prototype.
    The source radius and positive tolerance are obtained from its actual inverse,
    not from an assumption of global injectivity of the prototype. -/
theorem inverse_radius_stable {p : ℂ → ℂ} {R d : ℝ}
    (hR : 0 < R) (hRd : R < d) (hp : Schlicht p d) :
    ∃ q e : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < e ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisk →
      (∀ z ∈ Metric.closedBall (0 : ℂ) q, ‖p z-f z‖ ≤ e) → Schlicht f R := by
  obtain ⟨hd,c,g,hg,hm,hi⟩ := hp
  obtain ⟨s,t,e,hs,hst,ht,he,hseed,hmargin,hder⟩ := inverse_patch_parameters hR hRd
  let K : Set ℂ := Metric.closedBall 0 t
  let A : ℂ → ℂ := fun z => c+(d : ℂ)*z
  let T : ℂ → ℂ := fun z => g (A z)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hmap : MapsTo A K (Metric.ball c d) := by
    intro z hz
    have hz' : ‖z‖ ≤ t := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : A z-c = (d : ℂ)*z := by dsimp [A]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (lt_of_le_of_lt hz' ht) hd
  have hT : ContinuousOn T K := hg.continuousOn.comp hA.continuousOn hmap
  have hnon : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨z₀,hz₀,hmax⟩ := (isCompact_closedBall (0 : ℂ) t).exists_isMaxOn hnon hT.norm
  let q : ℝ := ‖T z₀‖
  have hq : q < 1 := by
    have h := hm (hmap hz₀)
    simpa [q,T,unitDisk,Metric.mem_ball,dist_zero_right] using h
  refine ⟨q,e,norm_nonneg _,hq,he,?_⟩
  intro f hf herr
  refine inverse_patch_stable hf hd hg hm hi hR hs hst ht ?_ hseed hmargin hder
  intro z hz
  apply herr
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hmax hz

#print axioms affine_inverse_certificate
#print axioms inverse_patch_stable
#print axioms inverse_patch_parameters
#print axioms inverse_radius_stable
end BlochFresh
