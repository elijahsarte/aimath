module

public import BlochFresh.ThreeAxisShear15
public import BlochFresh.FaceLocalUpper

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Local requirements replacing the assumed global radius cap and log-cap
    comparison in ThreeAxisInputs15. The continuous inverse of each closed
    triangle belongs to the selected sheet; no global ramification needed.
    All analytic inputs remain explicit parameters, not new axioms. -/
structure LocalShearData16 where
  f : ℂ → ℂ
  normalized : Normalized f
  cap : ℝ
  capPos : 0 < cap
  faces : ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (a b c o : ℂ) (u v : ℝ),
      Convex ℝ T ∧ f z ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ f z = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
      dist o a ≤ cap ∧ dist o b ≤ cap ∧ dist o c ≤ cap ∧ ContinuousOn h T ∧
      (∀ y ∈ T, f (h y) = y) ∧ h (f z) = z ∧
      deriv f (h a) = 0 ∧ deriv f (h b) = 0 ∧ deriv f (h c) = 0
  agPos : 0 < AG
  agUpper : AG ≤ agHi
  q : ℝ
  qBound : q ≤ -2022/1000000
  rem : ℝ
  remBound : rem ≤ (301/100 : ℝ)*Real.log 5*t15^2
  shape : ℝ
  shapeBound : shape ≤ (113/100 : ℝ)*t15^2
  E : ℝ
  ENonneg : 0 ≤ E
  logNormalization : ℝ
  greenIdentity : logNormalization = t15*q + rem - E
  geometryComparison : Real.log (cap/AG) ≤ logNormalization + shape

/-- The global inverse obstruction and Green/geometry combination are now
    deductions, rather than fields required of the external construction. -/
def three_axis_local_inputs16 (h : LocalShearData16) : ThreeAxisInputs15 where
  f := h.f
  normalized := h.normalized
  cap := h.cap
  capPos := h.capPos
  globalCap := radius_cap_from_triangular_faces h.normalized.1 h.capPos.le h.faces
  agPos := h.agPos
  agUpper := h.agUpper
  q := h.q
  qBound := h.qBound
  rem := h.rem
  remBound := h.remBound
  shape := h.shape
  shapeBound := h.shapeBound
  E := h.E
  ENonneg := h.ENonneg
  logCap := by
    have hG := h.greenIdentity
    have hC := h.geometryComparison
    linarith

theorem three_axis_local_witness16 (h : LocalShearData16) : UpperWitness upper15 :=
  three_axis_witness15 (three_axis_local_inputs16 h)

#print axioms three_axis_local_inputs16
#print axioms three_axis_local_witness16
end BlochFresh
