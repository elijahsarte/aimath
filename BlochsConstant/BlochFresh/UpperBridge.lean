module

public import BlochFresh.UpperScalar

@[expose] public section
namespace BlochFresh

/-- Precisely the external analytic/numerical inputs needed at the selected
    parameter from Zhang 2026, §8.1–8.4, including a genuine global radius cap.
    This is a structure of assumptions, not an axiom or an inhabited object. -/
structure ZhangInputs where
  f : ℂ → ℂ
  normalized : Normalized f
  cap : ℝ
  capPos : 0 < cap
  globalCap : RadiusCap f cap
  agPos : 0 < AG
  agUpper : AG ≤ agHi
  q : ℝ
  qBound : q ≤ -337/1000000
  I : ℝ
  -- Retain the t^3 term in the proof of Proposition 8.2, p.25.
  remainder : I ≤ shear*q +
    (18/5 + 1/16 + Real.log 50 + (1/2 + 8010*shear)*Real.log 2)*shear^2
  -- (8.2) and (8.3), dropping nonnegative energy.
  logCap : Real.log (cap/AG) ≤ I + Real.log (1 + 3/4*shear^2 + 9/16*shear^4)/2

 theorem shear_admissible : 0 < shear ∧ shear ≤ 1/10000 := by
  unfold shear; norm_num

 theorem improved_witness (h : ZhangInputs) : UpperWitness improved := by
  have hl := scalar_gain h.qBound h.remainder
  have hu := cap_from_log h.agPos h.capPos h.agUpper (le_trans h.logCap hl)
  exact ⟨h.f, h.normalized, fun r hr => le_trans (h.globalCap r hr) (le_of_lt hu)⟩

 theorem literature_relative_interval (hW : Guaranteed Wik) (hZ : ZhangInputs) :
    lowerDecimal ≤ B ∧ B ≤ improved :=
  global_interval (guaranteed_mono hW decimal_lower) (improved_witness hZ)
    (by unfold improved; norm_num)

 theorem exact_lower_interval (hW : Guaranteed Wik) (hZ : ZhangInputs) :
    Wik ≤ B ∧ B ≤ improved :=
  global_interval hW (improved_witness hZ) (by unfold improved; norm_num)

end BlochFresh
