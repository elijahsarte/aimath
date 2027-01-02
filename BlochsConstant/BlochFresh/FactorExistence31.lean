module

public import BlochFresh.WeakTensor30
public import BlochFresh.FactorCharts20

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Local Lipschitz regularity on full balls contained in the disk. This
    supplies local Sobolev regularity; mere a.e. differentiability would
    not suffice for Stoilow factorization. -/
def LocallyLipschitzDisk31 (G : ℂ → ℂ) : Prop :=
  ∀ z ∈ unitDisk, ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ Metric.ball z ε ⊆ unitDisk ∧
    ∀ x ∈ Metric.ball z ε, ∀ y ∈ Metric.ball z ε, ‖G x-G y‖ ≤ C*‖x-y‖

/-- A genuine real derivative almost everywhere, with a uniform Beltrami
    ratio. The two displayed complex expressions are twice the complex
    antilinear and linear derivatives respectively. -/
def BeltramiBound31 (G : ℂ → ℂ) (k : ℝ) : Prop :=
  ∀ᵐ z ∂(volume.restrict unitDisk), ∃ D : ℂ →L[ℝ] ℂ,
    HasFDerivAt G D z ∧ ‖D 1+Complex.I*D Complex.I‖ ≤ k*‖D 1-Complex.I*D Complex.I‖

/-- Classical measurable Riemann mapping and Stoilow factorization,
    restricted to locally Lipschitz maps on the disk. See Zhang Lemmas
    2.1 and 2.4, and RESEARCH31.md. No deformation existence or radius
    cap is asserted. K and L are mutually inverse only on the disk. -/
axiom stoilow_lipschitz31 (G : ℂ → ℂ) (k : ℝ)
    (hk : 0 ≤ k) (hk1 : k < 1) (hLip : LocallyLipschitzDisk31 G)
    (hB : BeltramiBound31 G k) :
    ∃ H K L : ℂ → ℂ, DifferentiableOn ℂ H unitDisk ∧
      ContinuousOn K unitDisk ∧ ContinuousOn L unitDisk ∧
      MapsTo K unitDisk unitDisk ∧ MapsTo L unitDisk unitDisk ∧
      K 0 = 0 ∧ L 0 = 0 ∧
      (∀ z ∈ unitDisk, H (K z) = G z) ∧
      (∀ z ∈ unitDisk, L (K z) = z) ∧ (∀ z ∈ unitDisk, K (L z) = z)

/-- Obtain the global holomorphic factor and its nonzero central derivative
    from a uniform distortion bound and local regularity of the raw map. -/
theorem factor_regular_exists31 {G F : ℂ → ℂ} {k : ℝ} {c : ℂ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hLip : LocallyLipschitzDisk31 G)
    (hB : BeltramiBound31 G k) (hF : HasStrictDerivAt F c 0) (hc : c ≠ 0)
    (hcenter : G =ᶠ[𝓝 (0 : ℂ)] F) :
    ∃ H K L : ℂ → ℂ, DifferentiableOn ℂ H unitDisk ∧
      ContinuousOn K unitDisk ∧ ContinuousOn L unitDisk ∧
      MapsTo K unitDisk unitDisk ∧ MapsTo L unitDisk unitDisk ∧
      K 0 = 0 ∧ L 0 = 0 ∧
      (∀ z ∈ unitDisk, H (K z) = G z) ∧
      (∀ z ∈ unitDisk, L (K z) = z) ∧ (∀ z ∈ unitDisk, K (L z) = z) ∧
      deriv H 0 ≠ 0 ∧ deriv K 0 ≠ 0 ∧
      Real.log (‖deriv H 0‖/‖c‖) = -Real.log ‖deriv K 0‖ := by
  obtain ⟨H,K,L,hH,hK,hL,hm,hlm,hK0,hL0,hfact,hl,hr⟩ :=
    stoilow_lipschitz31 G k hk hk1 hLip hB
  have hz : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hn := Metric.isOpen_ball.mem_nhds hz
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z := by
    filter_upwards [hn,hcenter] with z hz' hcenter'
    exact (hfact z hz').trans hcenter'
  have hi : ∀ᶠ z in 𝓝 (0 : ℂ), K (L z) = z := by
    filter_upwards [hn] with z hz'
    exact hr z hz'
  have ha := hH.analyticAt hn
  have hK' := (hK 0 hz).continuousAt hn
  have hL' := (hL 0 hz).continuousAt hn
  have hreg := factor_regular30 hF hc ha hL0 hL' he hi
  obtain ⟨hder,hlog⟩ := factor_green_log30 hF hc ha hK0 hK' hL0 hL' he hi
  exact ⟨H,K,L,hH,hK,hL,hm,hlm,hK0,hL0,hfact,hl,hr,hreg,hder,hlog⟩

/-- A finite segment partition transfers Lipschitz estimates across affine
    pieces. The parameter d measures distance along the straight segment. -/
theorem chain_secant31 (V : ℂ → ℂ) (x : ℕ → ℂ) (d : ℕ → ℝ) (C : ℝ)
    (n : ℕ) (hstep : ∀ i < n, ‖V (x (i+1))-V (x i)‖ ≤ C*(d (i+1)-d i)) :
    ‖V (x n)-V (x 0)‖ ≤ C*(d n-d 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun i hi => hstep i (by omega))
    have h1 := hstep n (by omega)
    have he : V (x (n+1))-V (x 0) = (V (x (n+1))-V (x n))+(V (x n)-V (x 0)) := by ring
    change ‖V (x (n+1))-V (x 0)‖ ≤ C*(d (n+1)-d 0)
    rw [he]
    exact le_trans (norm_add_le _ _) (by linarith)

/-- Use three finite straight-segment partitions in a regular chart to
    obtain the original secant bound across all intersected face edges. -/
theorem primitive_chain_secant31 {F V W X : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (x y : ℂ) (n : ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ)
    (h0 : z 0 = y) (hn : z n = x) (hd : d n-d 0 = ‖F x-F y‖)
    (hv : ∀ i < n, ‖V (z (i+1))-V (z i)‖ ≤ d (i+1)-d i)
    (hw : ∀ i < n, ‖W (z (i+1))-W (z i)‖ ≤ d (i+1)-d i)
    (hx : ∀ i < n, ‖X (z (i+1))-X (z i)‖ ≤ d (i+1)-d i) :
    (1-3*t)*‖F x-F y‖ ≤ ‖primitiveDeform23 F V W X t x-primitiveDeform23 F V W X t y‖ := by
  have hv' := chain_secant31 V z d 1 n (by simpa only [one_mul] using hv)
  have hw' := chain_secant31 W z d 1 n (by simpa only [one_mul] using hw)
  have hx' := chain_secant31 X z d 1 n (by simpa only [one_mul] using hx)
  rw [h0,hn,one_mul,hd] at hv' hw' hx'
  exact primitive_secant29 ht x y hv' hw' hx'

/-- On a flat chart, the complex linear and antilinear parts of an
    affine deformation composed with a holomorphic derivative c have the
    same factor norm |c|. Thus the local Beltrami inequality transports to
    the actual source chart, including at c=0. -/
theorem affine_beltrami31 {D : ℂ →L[ℝ] ℂ} {a b c : ℂ} {k : ℝ}
    (h1 : D 1 = a*c+b*(star c))
    (hi : D Complex.I = Complex.I*(a*c-b*(star c)))
    (hb : ‖b‖ ≤ k*‖a‖) :
    ‖D 1+Complex.I*D Complex.I‖ ≤ k*‖D 1-Complex.I*D Complex.I‖ := by
  have hplus : D 1+Complex.I*D Complex.I = (2 : ℂ)*(b*(star c)) := by
    rw [h1,hi]
    have hI : Complex.I*(Complex.I*(a*c-b*(star c))) = -(a*c-b*(star c)) := by
      rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
    rw [hI]
    ring
  have hminus : D 1-Complex.I*D Complex.I = (2 : ℂ)*(a*c) := by
    rw [h1,hi]
    have hI : Complex.I*(Complex.I*(a*c-b*(star c))) = -(a*c-b*(star c)) := by
      rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
    rw [hI]
    ring
  simp only [hplus,hminus,norm_mul]
  have hn : ‖star c‖ = ‖c‖ := Complex.norm_conj c
  rw [hn]
  have hh := mul_le_mul_of_nonneg_right hb (norm_nonneg c)
  have hhh := mul_le_mul_of_nonneg_left hh (norm_nonneg (2 : ℂ))
  calc
    ‖(2 : ℂ)‖*(‖b‖*‖c‖) ≤ ‖(2 : ℂ)‖*((k*‖a‖)*‖c‖) := hhh
    _ = k*(‖(2 : ℂ)‖*(‖a‖*‖c‖)) := by ring

/-- Revised parameter, not the earlier t15. -/
theorem distortion_number31 : (1+t29)/(1-t29) < (1000369/1000000 : ℝ) := by
  unfold t29
  norm_num

/-- Geometric hypotheses on the raw map alone, not on a presumed factor. -/
def RawFaceCover31 (G : ℂ → ℂ) (R : ℝ) : Prop :=
  ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (a b c o : ℂ) (u v : ℝ),
    Convex ℝ T ∧ G z ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
    0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ G z = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
    dist o a ≤ R ∧ dist o b ≤ R ∧ dist o c ≤ R ∧ ContinuousOn h T ∧
    (∀ y ∈ T, G (h y) = y) ∧ h (G z) = z ∧ MapsTo h T unitDisk ∧
    LocalBranching17 G (h a) ∧ LocalBranching17 G (h b) ∧ LocalBranching17 G (h c)

/-- A single factor with the global cap and the actual central log relation,
    produced from raw-map regularity, distortion and geometry. No cap or
    analytic normalization of the unknown factor is assumed. -/
theorem factor_cap_exists31 {G F : ℂ → ℂ} {k R : ℝ} {c : ℂ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hLip : LocallyLipschitzDisk31 G)
    (hB : BeltramiBound31 G k) (hF : HasStrictDerivAt F c 0) (hc : c ≠ 0)
    (hcenter : G =ᶠ[𝓝 (0 : ℂ)] F) (hR : 0 ≤ R) (hfaces : RawFaceCover31 G R) :
    ∃ H K L : ℂ → ℂ, DifferentiableOn ℂ H unitDisk ∧
      ContinuousOn K unitDisk ∧ ContinuousOn L unitDisk ∧
      MapsTo K unitDisk unitDisk ∧ MapsTo L unitDisk unitDisk ∧
      K 0 = 0 ∧ L 0 = 0 ∧
      (∀ z ∈ unitDisk, H (K z) = G z) ∧
      (∀ z ∈ unitDisk, L (K z) = z) ∧ (∀ z ∈ unitDisk, K (L z) = z) ∧
      deriv H 0 ≠ 0 ∧ deriv K 0 ≠ 0 ∧
      Real.log (‖deriv H 0‖/‖c‖) = -Real.log ‖deriv K 0‖ ∧ RadiusCap H R := by
  obtain ⟨H,K,L,hH,hK,hL,hm,hlm,hK0,hL0,hfact,hl,hr,hreg,hder,hlog⟩ :=
    factor_regular_exists31 hk hk1 hLip hB hF hc hcenter
  have hcap := cap_from_raw_faces20 (G := G) (H := H) (K := K) (L := L)
    hH hR hK hm hlm hfact hl hr hfaces
  exact ⟨H,K,L,hH,hK,hL,hm,hlm,hK0,hL0,hfact,hl,hr,hreg,hder,hlog,hcap⟩

#print axioms factor_regular_exists31
#print axioms chain_secant31
#print axioms primitive_chain_secant31
#print axioms affine_beltrami31
#print axioms distortion_number31
#print axioms factor_cap_exists31
end BlochFresh
