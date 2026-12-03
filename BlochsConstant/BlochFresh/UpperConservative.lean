module

public import BlochFresh.Baseline

@[expose] public section
namespace BlochFresh

/- Independent track: use only the stated Proposition 8.2 (9t²),
   not its finer intermediate remainder or the logarithm certificates. -/
noncomputable def fallbackUpper : ℝ := 471861652024 / 10^12
noncomputable def fallbackT : ℝ := 18/1000000
noncomputable def fallbackD : ℝ := 3028499999 / 10^18

 theorem conservative_admissible : 0 < fallbackT ∧ fallbackT ≤ 1/10000 := by
  unfold fallbackT; norm_num

 theorem conservative_scalar {q I : ℝ} (hq : q ≤ -337/1000000)
    (hI : I ≤ fallbackT*q + 9*fallbackT^2) :
    I + Real.log (1 + 3/4*fallbackT^2 + 9/16*fallbackT^4)/2 ≤ -fallbackD := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ fallbackT by unfold fallbackT; norm_num)
  have hp : 0 < 1 + (3:ℝ)/4*fallbackT^2 + 9/16*fallbackT^4 := by positivity
  have hs := Real.log_le_sub_one_of_pos hp
  unfold fallbackT fallbackD at *
  norm_num at *
  linarith

 theorem conservative_cap {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haHi : a ≤ 47186165345268178488 / 10^20)
    (hl : Real.log (b/a) ≤ -fallbackD) : b < fallbackUpper := by
  have hx : b/a ≤ Real.exp (-fallbackD) :=
    (Real.log_le_iff_le_exp (div_pos hb ha)).mp hl
  have hx' := (div_le_iff₀ ha).mp hx
  have h1 : b ≤ a * Real.exp (-fallbackD) := by simpa [mul_comm] using hx'
  have he : 0 < 1+fallbackD := by unfold fallbackD; norm_num
  have hle : 1+fallbackD ≤ Real.exp fallbackD := by linarith [Real.add_one_le_exp fallbackD]
  have hex : Real.exp (-fallbackD) ≤ 1/(1+fallbackD) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) he).2 hle
  have h2 := mul_le_mul_of_nonneg_right haHi (le_of_lt (Real.exp_pos (-fallbackD)))
  have h3 := mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ) ≤ 47186165345268178488 / 10^20)
  have h4 : (47186165345268178488 / 10^20 : ℝ) * (1/(1+fallbackD)) < fallbackUpper := by
    unfold fallbackD fallbackUpper; norm_num
  exact lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) h4

structure ConservativeInputs where
  f : ℂ → ℂ
  normalized : Normalized f
  cap : ℝ
  capPos : 0 < cap
  globalCap : RadiusCap f cap
  agPos : 0 < AG
  agUpper : AG ≤ 47186165345268178488 / 10^20
  q : ℝ
  qBound : q ≤ -337/1000000
  I : ℝ
  remainder : I ≤ fallbackT*q + 9*fallbackT^2
  logCap : Real.log (cap/AG) ≤ I + Real.log (1 + 3/4*fallbackT^2 + 9/16*fallbackT^4)/2

 theorem conservative_witness (h : ConservativeInputs) : UpperWitness fallbackUpper := by
  have hlog := conservative_scalar h.qBound h.remainder
  have hc := conservative_cap h.agPos h.capPos h.agUpper (le_trans h.logCap hlog)
  exact ⟨h.f, h.normalized, fun r hr => le_trans (h.globalCap r hr) (le_of_lt hc)⟩

 theorem conservative_interval (hW : Guaranteed Wik) (h : ConservativeInputs) :
    Wik ≤ B ∧ B ≤ fallbackUpper :=
  global_interval hW (conservative_witness h) (by unfold fallbackUpper; norm_num)

 theorem conservative_nonregression : fallbackUpper < Zhang := by
  unfold fallbackUpper Zhang; norm_num

end BlochFresh
