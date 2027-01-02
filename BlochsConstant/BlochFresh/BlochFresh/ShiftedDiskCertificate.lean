module

public import BlochFresh.CauchyCertificates

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- A derivative disk strictly in the right half-plane gives a quantitative
    secant bound, by comparison with a linear map. -/
theorem disk_derivative_secant {p : ℂ → ℂ} {a : ℂ} {s d m : ℝ}
    (hp : DifferentiableOn ℂ p (Metric.ball a s)) (hd : 0 < d)
    (hb : ∀ z ∈ Metric.ball a s, ‖deriv p z-(d : ℂ)‖ ≤ m)
    {x y : ℂ} (hx : x ∈ Metric.ball a s) (hy : y ∈ Metric.ball a s) :
    (d-m)*‖x-y‖ ≤ ‖p x-p y‖ := by
  let H : ℂ → ℂ := fun z => p z-(d : ℂ)*z
  have hD : ∀ z ∈ Metric.ball a s, HasDerivAt H (deriv p z-(d : ℂ)) z := by
    intro z hz
    have hl : HasDerivAt (fun y : ℂ => (d : ℂ)*y) (d : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (d : ℂ)
    exact ((hp z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.sub hl
  have hh : ∀ z ∈ Metric.ball a s, ‖deriv H z‖ ≤ m := by
    intro z hz
    rw [(hD z hz).deriv]
    exact hb z hz
  have hsec := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hD z hz).differentiableAt) hh (convex_ball a s) hy hx
  have heq : H x-H y = p x-p y-(d : ℂ)*(x-y) := by dsimp [H]; ring
  rw [heq] at hsec
  have h := norm_add_le ((d : ℂ)*(x-y)-(p x-p y)) (p x-p y)
  have heq' : (d : ℂ)*(x-y)-(p x-p y)+(p x-p y) = (d : ℂ)*(x-y) := by ring
  rw [heq', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
    norm_sub_rev ((d : ℂ)*(x-y)) (p x-p y)] at h
  linarith

/-- Only boundary data for a shifted source disk are required. The derivative
    bound propagates inward by maximum modulus, and Cauchy's estimate handles
    all analytic functions in the uniform approximation neighborhood. -/
theorem shifted_disk_certificate {f p : ℂ → ℂ} {a c : ℂ} {s q t R e d m : ℝ}
    (hf : DifferentiableOn ℂ f unitDisk) (hp : DifferentiableOn ℂ p unitDisk)
    (hs : 0 < s) (hq : ‖a‖+s ≤ q) (hqt : q < t) (ht : t < 1)
    (hR : 0 < R) (hd : 0 < d) (hgap : e/(t-q) < d-m)
    (herr : ∀ z ∈ Metric.closedBall (0 : ℂ) t, ‖p z-f z‖ ≤ e)
    (hbd : ∀ z ∈ Metric.sphere a s, R+e ≤ ‖p z-c‖)
    (hpd : ∀ z ∈ Metric.sphere a s, ‖deriv p z-(d : ℂ)‖ ≤ m)
    (hseed : ‖p a-c‖+e < R) : Schlicht f R := by
  have hKq : Metric.closedBall a s ⊆ Metric.closedBall (0 : ℂ) q := by
    intro z hz
    have hza : ‖z-a‖ ≤ s := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    have h := norm_add_le (z-a) a
    have heq : z-a+a = z := by ring
    rw [heq] at h
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  have hqu : Metric.closedBall (0 : ℂ) q ⊆ unitDisk := by
    intro z hz
    have hz' : ‖z‖ ≤ q := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    simpa [unitDisk,Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt hz' (lt_trans hqt ht)
  have hKu := hKq.trans hqu
  have hUu : Metric.ball a s ⊆ unitDisk := Metric.ball_subset_closedBall.trans hKu
  let G : ℂ → ℂ := fun z => deriv p z-(d : ℂ)
  have hG : DifferentiableOn ℂ G unitDisk := (hp.deriv Metric.isOpen_ball).sub_const (d : ℂ)
  have hGC : DiffContOnCl ℂ G (Metric.ball a s) := hG.diffContOnCl_ball hKu
  have hinner : ∀ z ∈ Metric.ball a s, ‖deriv p z-(d : ℂ)‖ ≤ m := by
    intro z hz
    change ‖G z‖ ≤ m
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hGC _ (subset_closure hz)
    intro w hw
    rw [frontier_ball a (ne_of_gt hs)] at hw
    exact hpd w hw
  apply isolation_from_value_error (p := p) (U := Metric.ball a s)
    (K := Metric.closedBall a s) (c := c) (m := d-m) hR hqt ht hf hp
    Metric.isOpen_ball Metric.ball_subset_closedBall (isCompact_closedBall _ _) hKq
    (fun z hz => hf.analyticAt (Metric.isOpen_ball.mem_nhds (hUu hz))) herr
  · intro z hz htarget
    by_contra hn
    have hsphere : z ∈ Metric.sphere a s := Metric.mem_sphere.mpr
      (le_antisymm (Metric.mem_closedBall.mp hz) (not_lt.mp (fun h => hn (Metric.mem_ball.mpr h))))
    exact (not_lt_of_ge (hbd z hsphere)) (by simpa [Metric.mem_ball,dist_eq_norm] using htarget)
  · exact hgap
  · intro z hz _
    have h' := norm_add_le ((d : ℂ)-deriv p z) (deriv p z)
    have heq : (d : ℂ)-deriv p z+deriv p z = (d : ℂ) := by ring
    rw [heq, norm_sub_rev (d : ℂ) (deriv p z), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h'
    linarith [hinner z hz]
  · intro x hx y hy _ _
    exact disk_derivative_secant (hp.mono hUu) hd hinner hx hy
  · exact ⟨a, Metric.mem_ball_self hs, hseed⟩

/-- Degree-29 primitive selected by the finite LP relaxation, not assumed
    to belong to the normalized analytic class. Its coefficient cell can be
    discharged independently of whether the cell is occupied. -/
def relaxedPrototype09 (z : ℂ) : ℂ := z-z^3/3
  - (100123943/100000000 : ℂ)*z^5 - (3481392/100000000 : ℂ)*z^7
  - (88141357/100000000 : ℂ)*z^9 + (33208070/100000000 : ℂ)*z^11
  - (47600154/100000000 : ℂ)*z^13 + (5682594/100000000 : ℂ)*z^15
  - (40793588/100000000 : ℂ)*z^17 + (70825142/100000000 : ℂ)*z^19
  - (27692122/100000000 : ℂ)*z^21 - (37128990/100000000 : ℂ)*z^23
  + (1320002/100000000 : ℂ)*z^25 + (88974819/100000000 : ℂ)*z^27
  - (100814574/100000000 : ℂ)*z^29

/-- The numerical circle inequalities are explicit hypotheses pending a
    kernel-checked bridge from the exact rational arc checker. -/
theorem relaxed_cell_46 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    (herr : ∀ z ∈ Metric.closedBall (0 : ℂ) (7/10), ‖relaxedPrototype09 z-f z‖ ≤ 1/1000)
    (hbd : ∀ z ∈ Metric.sphere (-(92/1000 : ℂ)*Complex.I) (568/1000),
      (462/1000 : ℝ) ≤ ‖relaxedPrototype09 z- (-(142/1000 : ℂ)*Complex.I)‖)
    (hpd : ∀ z ∈ Metric.sphere (-(92/1000 : ℂ)*Complex.I) (568/1000),
      ‖deriv relaxedPrototype09 z-2‖ ≤ 193/100)
    (hseed : ‖relaxedPrototype09 (-(92/1000 : ℂ)*Complex.I)- (-(142/1000 : ℂ)*Complex.I)‖+1/1000 < 23/50) :
    Schlicht f (23/50) := by
  have hp : DifferentiableOn ℂ relaxedPrototype09 unitDisk := by unfold relaxedPrototype09; fun_prop
  apply shifted_disk_certificate hf hp (a := -(92/1000 : ℂ)*Complex.I)
    (c := -(142/1000 : ℂ)*Complex.I) (s := 568/1000) (q := 66/100)
    (t := 7/10) (e := 1/1000) (d := 2) (m := 193/100)
  · norm_num
  · rw [norm_mul, Complex.norm_I, mul_one]
    have hcast : (-(92/1000 : ℂ)) = ((-(92/1000 : ℝ)) : ℂ) := by norm_num
    rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact herr
  · intro z hz
    exact le_trans (by norm_num) (hbd z hz)
  · exact hpd
  · exact hseed

#print axioms disk_derivative_secant
#print axioms shifted_disk_certificate
#print axioms relaxed_cell_46
end BlochFresh
