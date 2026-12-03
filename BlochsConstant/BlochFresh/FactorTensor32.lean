module

public import BlochFresh.RawTensor32

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace BlochFresh

/-- A.e. derivative information for the *same* quasiconformal chart used
    in the holomorphic factorization. The real derivatives are the actual
    derivatives of the two maps; the scalar is the actual derivative of H. -/
def FactorDerivativeData32 (G H K : ℂ → ℂ) : Prop :=
  ∀ᵐ z ∂(volume.restrict unitDisk), ∃ D E : ℂ →L[ℝ] ℂ,
    HasFDerivAt K D z ∧ HasFDerivAt G E z ∧ 0 < realJacobian32 D ∧
    0 < (deriv H (K z)).re^2+(deriv H (K z)).im^2 ∧
    E 1 = deriv H (K z)*D 1 ∧ E Complex.I = deriv H (K z)*D Complex.I

/-- Classical Stoilow factorization with its a.e. derivative information.
    This is MRMT, positive a.e. Jacobian of a quasiconformal homeomorphism,
    discreteness of critical points of a nonconstant holomorphic function,
    and the chain rule. See RESEARCH32.md. No Green identity is asserted. -/
axiom stoilow_derivatives32 (G : ℂ → ℂ) (k : ℝ)
    (hk : 0 ≤ k) (hk1 : k < 1) (hLip : LocallyLipschitzDisk31 G)
    (hB : BeltramiBound31 G k) (hn : ∃ z ∈ unitDisk, G z ≠ G 0) :
    ∃ H K L : ℂ → ℂ, DifferentiableOn ℂ H unitDisk ∧
      ContinuousOn K unitDisk ∧ ContinuousOn L unitDisk ∧
      MapsTo K unitDisk unitDisk ∧ MapsTo L unitDisk unitDisk ∧
      K 0 = 0 ∧ L 0 = 0 ∧
      (∀ z ∈ unitDisk, H (K z) = G z) ∧
      (∀ z ∈ unitDisk, L (K z) = z) ∧ (∀ z ∈ unitDisk, K (L z) = z) ∧
      FactorDerivativeData32 G H K

/-- The Green coefficients computed from the raw deformation equal those
    of the actual coordinate change almost everywhere. No independent
    choice of the Green tensor is necessary. -/
theorem factor_tensor_ae32 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      greenEntries32 (fderiv ℝ G z) = greenEntries32 (fderiv ℝ K z) := by
  filter_upwards [h] with z hz
  obtain ⟨D,E,hD,hE,hdet,hc,h1,hi⟩ := hz
  rw [hD.fderiv,hE.fderiv]
  exact green_chain32 D E (deriv H (K z)) hdet hc h1 hi

/-- Connect one and the same holomorphic factor to the raw radius cap,
    central normalization and Green coefficient identity. In particular,
    the tensor is no longer a separately postulated matrix field. -/
theorem factor_cap_tensor32 {G F : ℂ → ℂ} {k R : ℝ} {c : ℂ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hLip : LocallyLipschitzDisk31 G)
    (hB : BeltramiBound31 G k) (hnonconst : ∃ z ∈ unitDisk, G z ≠ G 0)
    (hF : HasStrictDerivAt F c 0) (hc : c ≠ 0)
    (hcenter : G =ᶠ[𝓝 (0 : ℂ)] F) (hR : 0 ≤ R) (hfaces : RawFaceCover31 G R) :
    ∃ H K L : ℂ → ℂ, DifferentiableOn ℂ H unitDisk ∧
      ContinuousOn K unitDisk ∧ ContinuousOn L unitDisk ∧
      MapsTo K unitDisk unitDisk ∧ MapsTo L unitDisk unitDisk ∧
      K 0 = 0 ∧ L 0 = 0 ∧
      (∀ z ∈ unitDisk, H (K z) = G z) ∧
      (∀ z ∈ unitDisk, L (K z) = z) ∧ (∀ z ∈ unitDisk, K (L z) = z) ∧
      deriv H 0 ≠ 0 ∧ deriv K 0 ≠ 0 ∧
      Real.log (‖deriv H 0‖/‖c‖) = -Real.log ‖deriv K 0‖ ∧ RadiusCap H R ∧
      (∀ᵐ z ∂(volume.restrict unitDisk),
        greenEntries32 (fderiv ℝ G z) = greenEntries32 (fderiv ℝ K z)) := by
  obtain ⟨H,K,L,hH,hK,hL,hm,hlm,hK0,hL0,hfact,hl,hr,hchain⟩ :=
    stoilow_derivatives32 G k hk hk1 hLip hB hnonconst
  have hz : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hnb := Metric.isOpen_ball.mem_nhds hz
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z := by
    filter_upwards [hnb,hcenter] with z hz' hcenter'
    exact (hfact z hz').trans hcenter'
  have hi : ∀ᶠ z in 𝓝 (0 : ℂ), K (L z) = z := by
    filter_upwards [hnb] with z hz'
    exact hr z hz'
  have ha := hH.analyticAt hnb
  have hK' := (hK 0 hz).continuousAt hnb
  have hL' := (hL 0 hz).continuousAt hnb
  have hreg := factor_regular30 hF hc ha hL0 hL' he hi
  obtain ⟨hder,hlog⟩ := factor_green_log30 hF hc ha hK0 hK' hL0 hL' he hi
  have hcap := cap_from_raw_faces20 (G := G) (H := H) (K := K) (L := L)
    hH hR hK hm hlm hfact hl hr hfaces
  exact ⟨H,K,L,hH,hK,hL,hm,hlm,hK0,hL0,hfact,hl,hr,hreg,hder,hlog,hcap,factor_tensor_ae32 hchain⟩

#print axioms factor_tensor_ae32
#print axioms factor_cap_tensor32
end BlochFresh
