module

public import BlochFresh.Core

@[expose] public section
namespace BlochFresh

noncomputable def AG : ℝ :=
  Real.Gamma (1/3) * Real.Gamma (11/12) /
    (Real.sqrt (1 + Real.sqrt 3) * Real.Gamma (1/4))
noncomputable def CG : ℝ := Real.sqrt 3 / 4 + 2/10000
noncomputable def Wik : ℝ := Real.sqrt 3 / 4 + 153/10000
noncomputable def Zhang : ℝ := 471861652113 / 10^12
noncomputable def improved : ℝ := 471861651863 / 10^12
noncomputable def lowerDecimal : ℝ := 448312701892 / 10^12

 theorem cg_lt_wik : CG < Wik := by unfold CG Wik; linarith
 theorem decimal_lower : lowerDecimal ≤ Wik := by
  unfold lowerDecimal Wik
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  by_contra! h
  have hsmall : Real.sqrt 3 < (1732050807568 / 10^12 : ℝ) := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr (le_of_lt hsmall))
    (add_nonneg (by norm_num : (0 : ℝ) ≤ 1732050807568 / 10^12) hp)
  nlinarith

 theorem upper_nonregression : improved < Zhang := by unfold improved Zhang; norm_num

/-- Explicit literature hypotheses; not a formalization of the papers. -/
 theorem paper_interval (hW : Guaranteed Wik) (hZ : UpperWitness Zhang) :
    lowerDecimal ≤ B ∧ B ≤ Zhang :=
  global_interval (guaranteed_mono hW decimal_lower) hZ (by unfold Zhang; norm_num)

end BlochFresh
