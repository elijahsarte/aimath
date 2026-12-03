module

public import BlochFresh.PublishedBounds10

@[expose] public section
namespace BlochFresh

noncomputable def t13 : ℝ := 165/1000000
noncomputable def gain13 : ℝ := 55625/10^12
noncomputable def upper13 : ℝ := 471861627206/10^12

/-- Analytic data for the nonperiodic signed deformation. The central lift
    is unsheared, the other first-cylinder lifts have shear +t, and the
    second-cylinder lifts have shear -t. See RESEARCH13.md for the derivation.
    E is the nonnegative Green correction divided by 2π. -/
structure SignedShearInputs13 where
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
  JBound : J ≤ Real.log 5
  E : ℝ
  ENonneg : 0 ≤ E
  logCap : Real.log (cap/AG) ≤
    t13*(2*qC-qAll-qU) + t13^2*J - E +
      Real.log (1+3/4*t13^2+9/16*t13^4)/2

/-- External analytic bridge: the construction and estimates in RESEARCH13.md
    use the compact and single-strip primitives, reflection symmetry, the
    measurable Riemann mapping theorem, and Green energy comparison.
    The numerical qC estimate and AG enclosure are Zhang §8, Lemma 8.3
    and Proposition 8.4. No final upper endpoint is assumed. -/
axiom signed_shear_inputs13 : Nonempty SignedShearInputs13

theorem log5_bound13 : Real.log 5 ≤ (5/3 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 5)).2
  have h := Real.one_add_div_pow_le_exp (m := 64) (x := (5/3 : ℝ)) (by norm_num)
  exact le_trans (by norm_num : (5 : ℝ) ≤ (1 + (5/3 : ℝ)/64)^64) h

theorem signed_shear_gain13 (h : SignedShearInputs13) :
    Real.log (h.cap/AG) ≤ -gain13 := by
  have ht : 0 ≤ t13 := by unfold t13; norm_num
  have hq : 2*h.qC-h.qAll-h.qU ≤ (-674/1000000 : ℝ) := by
    linarith [h.qCBound, h.qAllZero, h.qUZero]
  have hq' := mul_le_mul_of_nonneg_left hq ht
  have hj := mul_le_mul_of_nonneg_left (le_trans h.JBound log5_bound13) (sq_nonneg t13)
  have hs := shape_bound t13
  have hc := h.logCap
  have he := h.ENonneg
  unfold t13 gain13 at *
  norm_num at *
  linarith

theorem exp_gain13 : Real.exp (-gain13) ≤ 1/(1+gain13) := by
  have hp : 0 < 1+gain13 := by unfold gain13; norm_num
  have he := Real.exp_pos gain13
  have h := Real.add_one_le_exp gain13
  have h' : 1+gain13 ≤ Real.exp gain13 := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ he hp).2 h'

theorem rational_upper13 : agHi * (1/(1+gain13)) < upper13 := by
  unfold agHi gain13 upper13
  norm_num

theorem signed_shear_witness13 (h : SignedShearInputs13) : UpperWitness upper13 := by
  have hp : 0 < h.cap/AG := div_pos h.capPos h.agPos
  have hx : h.cap/AG ≤ Real.exp (-gain13) :=
    (Real.log_le_iff_le_exp hp).mp (signed_shear_gain13 h)
  have hx' : h.cap ≤ Real.exp (-gain13)*AG := (div_le_iff₀ h.agPos).mp hx
  have h1 : h.cap ≤ AG * Real.exp (-gain13) := by simpa [mul_comm] using hx'
  have h2 : AG * Real.exp (-gain13) ≤ agHi * Real.exp (-gain13) :=
    mul_le_mul_of_nonneg_right h.agUpper (le_of_lt (Real.exp_pos _))
  have h3 := mul_le_mul_of_nonneg_left exp_gain13 (show 0 ≤ agHi by unfold agHi; norm_num)
  have hu := lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) rational_upper13
  exact ⟨h.f, h.normalized, fun r hr => le_trans (h.globalCap r hr) hu.le⟩

theorem signed_shear_interval13 : Wik ≤ B ∧ B ≤ upper13 := by
  obtain ⟨h⟩ := signed_shear_inputs13
  exact global_interval wikstrom_published10 (signed_shear_witness13 h) (by unfold upper13; norm_num)

theorem signed_shear_improves13 : upper13 < improved := by
  unfold upper13 improved
  norm_num

#print axioms signed_shear_gain13
#print axioms signed_shear_witness13
#print axioms signed_shear_interval13
#print axioms signed_shear_improves13
end BlochFresh
