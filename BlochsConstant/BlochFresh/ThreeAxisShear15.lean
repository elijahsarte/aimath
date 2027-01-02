module

public import BlochFresh.SignedShear14

@[expose] public section
namespace BlochFresh

noncomputable def t15 : ℝ := 164/1000000
noncomputable def gain15 : ℝ := 166/10^9
noncomputable def upper15 : ℝ := 471861575124/10^12

/-- Exact finite projection identity underlying revision 14. -/
theorem rotation_projection15 (x y : ℝ) :
    x^2 + (-x/2-Real.sqrt 3*y/2)^2 + (-x/2+Real.sqrt 3*y/2)^2 =
      (3/2 : ℝ)*(x^2+y^2) := by
  have h : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  calc
    _ = (3/2 : ℝ)*x^2 + ((Real.sqrt 3)^2)*y^2/2 := by ring
    _ = _ := by rw [h]; ring

/-- Three nonperiodic rotated copies of the signed-shear field. The central
    disk remains unchanged. Geometry and energy matrices are exactly tested
    for every face combination in three_shear15.py. The global quasiregular
    and Green argument is an explicitly external research hypothesis. -/
structure ThreeAxisInputs15 where
  f : ℂ → ℂ
  normalized : Normalized f
  cap : ℝ
  capPos : 0 < cap
  globalCap : RadiusCap f cap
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
  logCap : Real.log (cap/AG) ≤ t15*q + rem + shape - E

axiom three_axis_inputs15 : Nonempty ThreeAxisInputs15

theorem three_axis_gain15 (h : ThreeAxisInputs15) :
    Real.log (h.cap/AG) ≤ -gain15 := by
  have ht : 0 ≤ t15 := by unfold t15; norm_num
  have hq := mul_le_mul_of_nonneg_left h.qBound ht
  have hlog : (301/100 : ℝ)*Real.log 5 ≤ (301/100 : ℝ)*(5/3) :=
    mul_le_mul_of_nonneg_left log5_bound13 (by norm_num)
  have hj := mul_le_mul_of_nonneg_right hlog (sq_nonneg t15)
  have hr := le_trans h.remBound hj
  have hs := h.shapeBound
  have hc := h.logCap
  have he := h.ENonneg
  unfold t15 gain15 at *
  norm_num at *
  linarith

theorem exp_gain15 : Real.exp (-gain15) ≤ 1/(1+gain15) := by
  have hp : 0 < 1+gain15 := by unfold gain15; norm_num
  have he := Real.exp_pos gain15
  have h := Real.add_one_le_exp gain15
  have h' : 1+gain15 ≤ Real.exp gain15 := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ he hp).2 h'

theorem rational_upper15 : agHi * (1/(1+gain15)) < upper15 := by
  unfold agHi gain15 upper15
  norm_num

theorem three_axis_witness15 (h : ThreeAxisInputs15) : UpperWitness upper15 := by
  have hp : 0 < h.cap/AG := div_pos h.capPos h.agPos
  have hx : h.cap/AG ≤ Real.exp (-gain15) :=
    (Real.log_le_iff_le_exp hp).mp (three_axis_gain15 h)
  have hx' : h.cap ≤ Real.exp (-gain15)*AG := (div_le_iff₀ h.agPos).mp hx
  have h1 : h.cap ≤ AG * Real.exp (-gain15) := by simpa [mul_comm] using hx'
  have h2 : AG * Real.exp (-gain15) ≤ agHi * Real.exp (-gain15) :=
    mul_le_mul_of_nonneg_right h.agUpper (le_of_lt (Real.exp_pos _))
  have h3 := mul_le_mul_of_nonneg_left exp_gain15 (show 0 ≤ agHi by unfold agHi; norm_num)
  have hu := lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) rational_upper15
  exact ⟨h.f, h.normalized, fun r hr => le_trans (h.globalCap r hr) hu.le⟩

theorem three_axis_interval15 : Wik ≤ B ∧ B ≤ upper15 := by
  obtain ⟨h⟩ := three_axis_inputs15
  exact global_interval wikstrom_published10 (three_axis_witness15 h) (by unfold upper15; norm_num)

theorem three_axis_improves15 : upper15 < upper14 := by
  unfold upper15 upper14
  norm_num

#print axioms rotation_projection15
#print axioms three_axis_gain15
#print axioms three_axis_witness15
#print axioms three_axis_interval15
#print axioms three_axis_improves15
end BlochFresh
