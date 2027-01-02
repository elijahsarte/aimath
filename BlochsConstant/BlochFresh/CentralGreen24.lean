module

public import BlochFresh.PrimitiveSum23

@[expose] public section
noncomputable section
namespace BlochFresh

def t24 : ℝ := 182/1000000
def gain24 : ℝ := 183/10^9
def upper24 : ℝ := 471861567103/10^12

/-- The actual inscribed disk of the centered hyperbolic triangle contains
    radius 23/100. The formula for its sides is from Zhang, Prop. 8.2. -/
theorem central_radius24 (c : ℝ) (hc : 1 ≤ c)
    (hcsq : c^2 = (5+3*Real.sqrt 3)/2) : (23/100 : ℝ) ≤ c-Real.sqrt (c^2-1) := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs' : Real.sqrt 3 ≤ (7/4 : ℝ) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt 3+7/4 by linarith)
    nlinarith
  have hc' : c ≤ (227/100 : ℝ) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < c+227/100 by linarith)
    nlinarith
  have hnon : 0 ≤ c^2-1 := by
    nlinarith [mul_nonneg (show 0 ≤ c-1 by linarith) (show 0 ≤ c+1 by linarith)]
  have hr := Real.sq_sqrt hnon
  by_contra! h
  have hp := mul_pos (show 0 < Real.sqrt (c^2-1)-(c-23/100) by linarith)
    (show 0 < Real.sqrt (c^2-1)+(c-23/100) by linarith [Real.sqrt_nonneg (c^2-1)])
  nlinarith

theorem log_central24 : Real.log (100/23) ≤ (59/40 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 100/23)).2
  have h := Real.one_add_div_pow_le_exp (m := 256) (x := (59/40 : ℝ)) (by norm_num)
  exact le_trans (by norm_num : (100/23 : ℝ) ≤ (1+(59/40 : ℝ)/256)^256) h

/-- A larger undeformed central disk reduces the uniform Green remainder.
    This scalar deduction does not assert the existence of the deformation. -/
theorem central_gain24 {q rem shape E L : ℝ}
    (hq : q ≤ -2022/1000000)
    (hr : rem ≤ (301/100 : ℝ)*Real.log (100/23)*t24^2)
    (hs : shape ≤ (113/100 : ℝ)*t24^2) (he : 0 ≤ E)
    (hL : L ≤ t24*q+rem+shape-E) : L ≤ -gain24 := by
  have ht : 0 ≤ t24 := by unfold t24; norm_num
  have hq' := mul_le_mul_of_nonneg_left hq ht
  have hlog := mul_le_mul_of_nonneg_left log_central24 (by norm_num : (0 : ℝ) ≤ 301/100)
  have hr' := le_trans hr (mul_le_mul_of_nonneg_right hlog (sq_nonneg t24))
  unfold t24 gain24 at *
  norm_num at *
  linarith

theorem exp_gain24 : Real.exp (-gain24) ≤ 1/(1+gain24) := by
  have hp : 0 < 1+gain24 := by unfold gain24; norm_num
  have he := Real.exp_pos gain24
  have h := Real.add_one_le_exp gain24
  have h' : 1+gain24 ≤ Real.exp gain24 := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ he hp).2 h'

theorem rational_upper24 : agHi*(1/(1+gain24)) < upper24 := by
  unfold agHi gain24 upper24
  norm_num

/-- Conditional upper witness for the larger parameter. The raw radius cap,
    integral comparison, and value/energy tests must refer to the same map. -/
theorem central_green_witness24 {H : ℂ → ℂ} {R R0 c0 N q rem shape E I J : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hR : 0 < R) (hR0 : 0 < R0)
    (hc0 : 0 < c0) (hN : 0 < N) (hNval : N ≤ ‖deriv H 0‖)
    (hcap : RadiusCap H R) (hAG : 0 < AG) (hAGupper : AG ≤ agHi)
    (hbase : R0 = AG*c0) (hq : q ≤ -2022/1000000)
    (hrem : rem ≤ (301/100 : ℝ)*Real.log (100/23)*t24^2)
    (hshape : shape ≤ (113/100 : ℝ)*t24^2) (hE : 0 ≤ E)
    (hgeom : Real.log (R/R0) ≤ shape)
    (hI : I ≤ t24*q+rem) (henergy : E = -J)
    (hvalue : Real.log (N/c0) = -I-J) : UpperWitness upper24 := by
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hw : N ≤ (1-‖(0 : ℂ)‖^2)*‖deriv H 0‖ := by simpa using hNval
  obtain ⟨f,hf,hfCap⟩ := upper_from_weighted_derivative hzero hH hN hcap hw
  have hlog : Real.log (c0/N) = -Real.log (N/c0) := by
    rw [Real.log_div (ne_of_gt hc0) (ne_of_gt hN), Real.log_div (ne_of_gt hN) (ne_of_gt hc0)]
    ring
  have h := green_identity22 henergy hvalue
  have hl : Real.log ((R/N)/AG) ≤ t24*q+rem+shape-E := by
    rw [raw_log_cap19 hR hR0 hc0 hN hAG hbase, hlog, h]
    linarith
  have hg := central_gain24 hq hrem hshape hE hl
  have hp : 0 < (R/N)/AG := div_pos (div_pos hR hN) hAG
  have hx : (R/N)/AG ≤ Real.exp (-gain24) := (Real.log_le_iff_le_exp hp).mp hg
  have hx' : R/N ≤ Real.exp (-gain24)*AG := (div_le_iff₀ hAG).mp hx
  have h1 : R/N ≤ AG*Real.exp (-gain24) := by simpa [mul_comm] using hx'
  have h2 : AG*Real.exp (-gain24) ≤ agHi*Real.exp (-gain24) :=
    mul_le_mul_of_nonneg_right hAGupper (le_of_lt (Real.exp_pos _))
  have h3 := mul_le_mul_of_nonneg_left exp_gain24 (show 0 ≤ agHi by unfold agHi; norm_num)
  have hu := lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) rational_upper24
  exact ⟨f,hf,fun r hr => le_trans (hfCap r hr) hu.le⟩

#print axioms central_radius24
#print axioms log_central24
#print axioms central_gain24
#print axioms central_green_witness24
end BlochFresh
