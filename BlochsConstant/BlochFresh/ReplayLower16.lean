module

public import BlochFresh.CriticalCoefficient15
public import BlochFresh.ThreeAxisShear15

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Cubic coefficient of the Taylor series of the derivative. -/
def a3Coeff16 (f : ℂ → ℂ) : ℂ := deriv (deriv (deriv (deriv f))) 0 / 6

def nearLimit16 : ℝ := Real.sqrt 3 / 4 + 15304/1000000

def targetLower16 : ℝ := Real.sqrt 3 / 4 + 15303/1000000

def targetDecimal16 : ℝ := 448315701892/10^12

/-- Both branches must use the same threshold from the published archive.
    The near premise is Proposition 7.1(i)-(ii) and its minimax argument.
    The away premise is NOT imported: all 24 fresh Arb sectors at the new
    target are needed before it can be supplied. -/
theorem lower_from_split16 (eta : ℝ)
    (near : ∀ f : ℂ → ℂ, BlochNormalized f → ‖a3Coeff16 f‖ ≤ eta →
      ∀ r : ℝ, 0 < r → r < nearLimit16 → Schlicht f r)
    (away : ∀ f : ℂ → ℂ, BlochNormalized f → eta ≤ ‖a3Coeff16 f‖ →
      ∀ r : ℝ, 0 < r → r < targetLower16 → Schlicht f r) : Guaranteed targetLower16 := by
  apply guaranteed_of_blochNormalized
  intro f hf r hr hlt
  by_cases h : ‖a3Coeff16 f‖ ≤ eta
  · apply near f hf h r hr
    apply lt_trans hlt
    unfold targetLower16 nearLimit16
    linarith
  · exact away f hf (le_of_lt (lt_of_not_ge h)) r hr hlt

theorem target_improves16 : Wik < targetLower16 := by
  unfold Wik targetLower16
  linarith

theorem target_decimal16 : targetDecimal16 ≤ targetLower16 := by
  have h := decimal_lower
  unfold lowerDecimal Wik at h
  unfold targetDecimal16 targetLower16
  linarith

theorem interval_from_split16 (eta : ℝ)
    (near : ∀ f : ℂ → ℂ, BlochNormalized f → ‖a3Coeff16 f‖ ≤ eta →
      ∀ r : ℝ, 0 < r → r < nearLimit16 → Schlicht f r)
    (away : ∀ f : ℂ → ℂ, BlochNormalized f → eta ≤ ‖a3Coeff16 f‖ →
      ∀ r : ℝ, 0 < r → r < targetLower16 → Schlicht f r) :
    targetDecimal16 ≤ B ∧ B ≤ improved := by
  obtain ⟨h⟩ := zhang_analytic_inputs10
  exact global_interval (guaranteed_mono (lower_from_split16 eta near away) target_decimal16)
    (improved_witness h) (by unfold improved; norm_num)

#print axioms lower_from_split16
#print axioms target_improves16
#print axioms target_decimal16
#print axioms interval_from_split16
end BlochFresh
