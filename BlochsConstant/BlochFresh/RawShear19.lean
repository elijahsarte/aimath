module

public import BlochFresh.FanOverlap18

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- The raw holomorphic factor need not be normalized before establishing
    the radius cap. The chart and branching conditions are the genuine
    geometric obligations for that particular factor. -/
theorem raw_branching_cap19 {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H unitDisk)
    {R : ℝ} (hR : 0 ≤ R)
    (faces : ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (a b c o : ℂ) (u v : ℝ),
      Convex ℝ T ∧ H z ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ H z = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
      dist o a ≤ R ∧ dist o b ≤ R ∧ dist o c ≤ R ∧ ContinuousOn h T ∧
      (∀ y ∈ T, H (h y) = y) ∧ h (H z) = z ∧
      MapsTo h T unitDisk ∧ LocalBranching17 H (h a) ∧
      LocalBranching17 H (h b) ∧ LocalBranching17 H (h c)) : RadiusCap H R := by
  apply radius_cap_from_triangular_faces hH hR
  intro z hz
  obtain ⟨T,h,a,b,c,o,u,v,hT,hfz,ha,hb,hc,hu,hv,huv,he,hoa,hob,hoc,hh,hi,hs,hm,ba,bb,bc⟩ := faces z hz
  exact ⟨T,h,a,b,c,o,u,v,hT,hfz,ha,hb,hc,hu,hv,huv,he,hoa,hob,hoc,hh,hi,hs,
    critical_of_local_branching17 hH (hm ha) ba,
    critical_of_local_branching17 hH (hm hb) bb,
    critical_of_local_branching17 hH (hm hc) bc⟩

/-- Separate the two classical normalization identities: a raw triangular
    cap R and the derivative N at the chosen regular center. The undeformed
    radius R0 and derivative c0 satisfy R0 = AG*c0. The normalized log cap
    is a consequence, not an additional hypothesis. -/
theorem raw_log_cap19 {R R0 c0 N : ℝ}
    (hR : 0 < R) (hR0 : 0 < R0) (hc0 : 0 < c0) (hN : 0 < N)
    (hAG : 0 < AG) (hbase : R0 = AG*c0) :
    Real.log ((R/N)/AG) = Real.log (R/R0) + Real.log (c0/N) := by
  have hratio : (R/N)/AG = (R/R0)*(c0/N) := by
    rw [hbase]
    field_simp [ne_of_gt hN, ne_of_gt hAG, ne_of_gt hc0]
  rw [hratio, Real.log_mul (ne_of_gt (div_pos hR hR0)) (ne_of_gt (div_pos hc0 hN))]

/-- The sign and rotation identities for the three first variations yield
    their combined coefficient. Integrability, symmetry of the actual
    strip fields, and the published numerical estimate remain separate. -/
theorem first_variation19 (qC qAll qU q₁ q₂ q₃ : ℝ)
    (hC : qC ≤ -337/1000000) (hAll : qAll = 0) (hU : qU = 0)
    (h₁ : q₁ = 2*qC-qAll-qU) (h₂ : q₂ = q₁) (h₃ : q₃ = q₁) :
    q₁+q₂+q₃ ≤ -2022/1000000 := by
  linarith

/-- Normalize the raw factor using a single regular point and feed the
    resulting actual witness into the previously checked three-axis bound.
    No axiom asserting a normalized radius cap is introduced. -/
theorem raw_three_axis_witness19 {H : ℂ → ℂ} {R R0 c0 N q rem shape E : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hR : 0 < R) (hR0 : 0 < R0)
    (hc0 : 0 < c0) (hN : 0 < N) (hNval : N ≤ ‖deriv H 0‖)
    (hcap : RadiusCap H R) (hAG : 0 < AG) (hAGupper : AG ≤ agHi)
    (hbase : R0 = AG*c0) (hq : q ≤ -2022/1000000)
    (hrem : rem ≤ (301/100 : ℝ)*Real.log 5*t15^2)
    (hshape : shape ≤ (113/100 : ℝ)*t15^2) (hE : 0 ≤ E)
    (hgeom : Real.log (R/R0) ≤ shape)
    (hgreen : Real.log (c0/N) ≤ t15*q+rem-E) : UpperWitness upper15 := by
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hw : N ≤ (1-‖(0 : ℂ)‖^2)*‖deriv H 0‖ := by simpa using hNval
  obtain ⟨f,hf,hfCap⟩ := upper_from_weighted_derivative hzero hH hN hcap hw
  apply three_axis_witness15
  refine ⟨f, hf, R/N, div_pos hR hN, hfCap, hAG, hAGupper,
    q, hq, rem, hrem, shape, hshape, E, hE, ?_⟩
  rw [raw_log_cap19 hR hR0 hc0 hN hAG hbase]
  linarith

#print axioms raw_branching_cap19
#print axioms raw_log_cap19
#print axioms first_variation19
#print axioms raw_three_axis_witness19
end BlochFresh
