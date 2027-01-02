module

public import BlochFresh.SignedShear13

@[expose] public section
namespace BlochFresh

noncomputable def t14 : ℝ := 279/1000000
noncomputable def gain14 : ℝ := 93988/10^12
noncomputable def upper14 : ℝ := 471861609104/10^12

/-- Analytic data for the nonperiodic signed deformation. The central lift
    is unsheared, the other first-cylinder lifts have shear +t, and the
    second-cylinder lifts have shear -t. See RESEARCH14.md for the derivation.
    E is the nonnegative Green correction divided by 2π. -/
structure SignedShearInputs14 where
  f : ℂ → ℂ
  normalized : Normalized f
  cap : ℝ
  capPos : 0 < cap
  globalCap : RadiusCap f cap
  agPos : 0 < AG
  agUpper : AG ≤ agHi
  qC : ℝ
  qCBound : qC ≤ -337/1000000
  qAll : ℝ
  qAllZero : qAll = 0
  qU : ℝ
  qUZero : qU = 0
  J : ℝ
  JBound : J ≤ Real.log 5 / 2
  E : ℝ
  ENonneg : 0 ≤ E
  logCap : Real.log (cap/AG) ≤
    t14*(2*qC-qAll-qU) + t14^2*J - E +
      Real.log (1+3/4*t14^2+9/16*t14^4)/2

/-- External analytic bridge: the construction and estimates in RESEARCH14.md
    use the compact and single-strip primitives, reflection symmetry, the
    measurable Riemann mapping theorem, and Green energy comparison.
    The quadratic bound uses rotational averaging; the numerical qC estimate and AG enclosure are Zhang §8, Lemma 8.3
    and Proposition 8.4. No final upper endpoint is assumed. -/
axiom signed_shear_inputs14 : Nonempty SignedShearInputs14

theorem signed_shear_gain14 (h : SignedShearInputs14) :
    Real.log (h.cap/AG) ≤ -gain14 := by
  have ht : 0 ≤ t14 := by unfold t14; norm_num
  have hq : 2*h.qC-h.qAll-h.qU ≤ (-674/1000000 : ℝ) := by
    linarith [h.qCBound, h.qAllZero, h.qUZero]
  have hq' := mul_le_mul_of_nonneg_left hq ht
  have hjb : h.J ≤ (5/6 : ℝ) := by linarith [h.JBound, log5_bound13]
  have hj := mul_le_mul_of_nonneg_left hjb (sq_nonneg t14)
  have hs := shape_bound t14
  have hc := h.logCap
  have he := h.ENonneg
  unfold t14 gain14 at *
  norm_num at *
  linarith

theorem exp_gain14 : Real.exp (-gain14) ≤ 1/(1+gain14) := by
  have hp : 0 < 1+gain14 := by unfold gain14; norm_num
  have he := Real.exp_pos gain14
  have h := Real.add_one_le_exp gain14
  have h' : 1+gain14 ≤ Real.exp gain14 := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ he hp).2 h'

theorem rational_upper14 : agHi * (1/(1+gain14)) < upper14 := by
  unfold agHi gain14 upper14
  norm_num

theorem signed_shear_witness14 (h : SignedShearInputs14) : UpperWitness upper14 := by
  have hp : 0 < h.cap/AG := div_pos h.capPos h.agPos
  have hx : h.cap/AG ≤ Real.exp (-gain14) :=
    (Real.log_le_iff_le_exp hp).mp (signed_shear_gain14 h)
  have hx' : h.cap ≤ Real.exp (-gain14)*AG := (div_le_iff₀ h.agPos).mp hx
  have h1 : h.cap ≤ AG * Real.exp (-gain14) := by simpa [mul_comm] using hx'
  have h2 : AG * Real.exp (-gain14) ≤ agHi * Real.exp (-gain14) :=
    mul_le_mul_of_nonneg_right h.agUpper (le_of_lt (Real.exp_pos _))
  have h3 := mul_le_mul_of_nonneg_left exp_gain14 (show 0 ≤ agHi by unfold agHi; norm_num)
  have hu := lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) rational_upper14
  exact ⟨h.f, h.normalized, fun r hr => le_trans (h.globalCap r hr) hu.le⟩

theorem signed_shear_interval14 : Wik ≤ B ∧ B ≤ upper14 := by
  obtain ⟨h⟩ := signed_shear_inputs14
  exact global_interval wikstrom_published10 (signed_shear_witness14 h) (by unfold upper14; norm_num)

theorem signed_shear_improves14 : upper14 < upper13 := by
  unfold upper14 upper13
  norm_num

#print axioms signed_shear_gain14
#print axioms signed_shear_witness14
#print axioms signed_shear_interval14
#print axioms signed_shear_improves14
end BlochFresh
