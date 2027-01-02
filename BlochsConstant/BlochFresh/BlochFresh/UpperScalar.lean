module

public import BlochFresh.Baseline

@[expose] public section
namespace BlochFresh

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Elementary rational certificates for logarithms, no numerical oracle. -/
theorem log2_bound : Real.log 2 ≤ (695/1000 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).2
  have h := Real.one_add_div_pow_le_exp (m := 256) (x := (695/1000 : ℝ)) (by norm_num)
  exact le_trans (by norm_num : (2 : ℝ) ≤ (1 + (695/1000 : ℝ) / (256 : ℝ))^256) h

theorem log50_bound : Real.log 50 ≤ (393/100 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 50)).2
  have h := Real.one_add_div_pow_le_exp (m := 512) (x := (393/100 : ℝ)) (by norm_num)
  have h8 : (106308/100000 : ℝ) ≤ (1 + (393/100 : ℝ) / 512)^8 := by norm_num
  have h64 : (1631/1000 : ℝ) ≤ (106308/100000 : ℝ)^8 := by norm_num
  have h512 : (50 : ℝ) ≤ (1631/1000 : ℝ)^8 := by norm_num
  calc
    (50 : ℝ) ≤ (1631/1000 : ℝ)^8 := h512
    _ ≤ ((106308/100000 : ℝ)^8)^8 := by gcongr
    _ ≤ (((1 + (393/100 : ℝ) / 512)^8)^8)^8 := by gcongr
    _ = (1 + (393/100 : ℝ) / 512)^512 := by simp only [← pow_mul]
    _ ≤ Real.exp (393/100 : ℝ) := h

noncomputable def shear : ℝ := 199/10000000
noncomputable def agHi : ℝ := 47186165345268178488 / 10^20
noncomputable def d : ℝ := 3369605949 / 10^18

/-- The shape contribution from Zhang (8.2), improved using log(1+x) ≤ x. -/
theorem shape_bound (t : ℝ) :
    Real.log (1 + 3/4*t^2 + 9/16*t^4) / 2 ≤ 3/8*t^2 + 9/32*t^4 := by
  have hp : 0 < 1 + (3:ℝ)/4*t^2 + 9/16*t^4 := by positivity
  have h := Real.log_le_sub_one_of_pos hp
  linarith

/-- Direct exact arithmetic at one admissible shear.  Remainder cubic is
    not prematurely replaced by its worst value at 10^-4. -/
theorem scalar_gain {q I : ℝ} (hq : q ≤ -337/1000000)
    (hI : I ≤ shear*q +
      (18/5 + 1/16 + Real.log 50 + (1/2 + 8010*shear)*Real.log 2)*shear^2) :
    I + Real.log (1 + 3/4*shear^2 + 9/16*shear^4)/2 ≤ -d := by
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ shear by unfold shear; norm_num)
  have hl2 := mul_le_mul_of_nonneg_left log2_bound
    (show 0 ≤ 1/2 + 8010*shear by unfold shear; norm_num)
  have hc : 18/5 + 1/16 + Real.log 50 + (1/2 + 8010*shear)*Real.log 2 ≤
      18/5 + 1/16 + 393/100 + (1/2 + 8010*shear)*(695/1000) := by
    linarith [log50_bound]
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg shear)
  have hs := shape_bound shear
  unfold shear d at *
  norm_num at *
  linarith

/-- Exponential is bounded from above by the reciprocal of 1+d. -/
theorem exp_gain : Real.exp (-d) ≤ 1/(1+d) := by
  have hp : 0 < 1+d := by unfold d; norm_num
  have he := Real.exp_pos d
  have h := Real.add_one_le_exp d
  have h' : 1+d ≤ Real.exp d := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ he hp).2 h'

 theorem rational_upper : agHi * (1/(1+d)) < improved := by
  unfold agHi d improved
  norm_num

 theorem cap_from_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haHi : a ≤ agHi) (hl : Real.log (b/a) ≤ -d) : b < improved := by
  have hba : 0 < b/a := div_pos hb ha
  have hx : b/a ≤ Real.exp (-d) := (Real.log_le_iff_le_exp hba).mp hl
  have hx' : b ≤ Real.exp (-d)*a := (div_le_iff₀ ha).mp hx
  have h1 : b ≤ a * Real.exp (-d) := by simpa [mul_comm] using hx'
  have h2 : a * Real.exp (-d) ≤ agHi * Real.exp (-d) :=
    mul_le_mul_of_nonneg_right haHi (le_of_lt (Real.exp_pos _))
  have h3 := mul_le_mul_of_nonneg_left exp_gain (show 0 ≤ agHi by unfold agHi; norm_num)
  exact lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) rational_upper

end BlochFresh
