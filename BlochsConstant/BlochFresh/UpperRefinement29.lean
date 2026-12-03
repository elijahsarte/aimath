module

public import BlochFresh.TensorTrial28

@[expose] public section
noncomputable section
namespace BlochFresh

def t29 : ℝ := 184/1000000
def gain29 : ℝ := 1856/10^10
def upper29 : ℝ := 471861565876/10^12

/-- The actual inscribed disk of the centered hyperbolic triangle contains
    radius 467/2000. The formula for its sides is from Zhang, Prop. 8.2. -/
theorem central_radius29 (c : ℝ) (hc : 1 ≤ c)
    (hcsq : c^2 = (5+3*Real.sqrt 3)/2) : (467/2000 : ℝ) ≤ c-Real.sqrt (c^2-1) := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs' : Real.sqrt 3 ≤ (17321/10000 : ℝ) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt 3+17321/10000 by linarith)
    nlinarith
  have hc' : c ≤ (2258/1000 : ℝ) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < c+2258/1000 by linarith)
    nlinarith
  have hnon : 0 ≤ c^2-1 := by
    nlinarith [mul_nonneg (show 0 ≤ c-1 by linarith) (show 0 ≤ c+1 by linarith)]
  have hr := Real.sq_sqrt hnon
  by_contra! h
  have hp := mul_pos (show 0 < Real.sqrt (c^2-1)-(c-467/2000) by linarith)
    (show 0 < Real.sqrt (c^2-1)+(c-467/2000) by linarith [Real.sqrt_nonneg (c^2-1)])
  nlinarith

theorem log_central29 : Real.log (2000/467) ≤ (73/50 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2000/467)).2
  have h := Real.one_add_div_pow_le_exp (m := 256) (x := (73/50 : ℝ)) (by norm_num)
  exact le_trans (by norm_num : (2000/467 : ℝ) ≤ (1+(73/50 : ℝ)/256)^256) h

/-- A larger undeformed central disk reduces the uniform Green remainder.
    This scalar deduction does not assert the existence of the deformation. -/
theorem central_gain29 {q rem shape E L : ℝ}
    (hq : q ≤ -2022/1000000)
    (hr : rem ≤ (3000001/1000000 : ℝ)*Real.log (2000/467)*t29^2)
    (hs : shape ≤ (1125001/1000000 : ℝ)*t29^2) (he : 0 ≤ E)
    (hL : L ≤ t29*q+rem+shape-E) : L ≤ -gain29 := by
  have ht : 0 ≤ t29 := by unfold t29; norm_num
  have hq' := mul_le_mul_of_nonneg_left hq ht
  have hlog := mul_le_mul_of_nonneg_left log_central29 (by norm_num : (0 : ℝ) ≤ 3000001/1000000)
  have hr' := le_trans hr (mul_le_mul_of_nonneg_right hlog (sq_nonneg t29))
  unfold t29 gain29 at *
  norm_num at *
  linarith

theorem exp_gain29 : Real.exp (-gain29) ≤ 1/(1+gain29) := by
  have hp : 0 < 1+gain29 := by unfold gain29; norm_num
  have he := Real.exp_pos gain29
  have h := Real.add_one_le_exp gain29
  have h' : 1+gain29 ≤ Real.exp gain29 := by linarith
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ he hp).2 h'

theorem rational_upper29 : agHi*(1/(1+gain29)) < upper29 := by
  unfold agHi gain29 upper29
  norm_num

/-- Conditional upper witness for the larger parameter. The raw radius cap,
    integral comparison, and value/energy tests must refer to the same map. -/
theorem central_green_witness29 {H : ℂ → ℂ} {R R0 c0 N q rem shape E I J : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hR : 0 < R) (hR0 : 0 < R0)
    (hc0 : 0 < c0) (hN : 0 < N) (hNval : N ≤ ‖deriv H 0‖)
    (hcap : RadiusCap H R) (hAG : 0 < AG) (hAGupper : AG ≤ agHi)
    (hbase : R0 = AG*c0) (hq : q ≤ -2022/1000000)
    (hrem : rem ≤ (3000001/1000000 : ℝ)*Real.log (2000/467)*t29^2)
    (hshape : shape ≤ (1125001/1000000 : ℝ)*t29^2) (hE : 0 ≤ E)
    (hgeom : Real.log (R/R0) ≤ shape)
    (hI : I ≤ t29*q+rem) (henergy : E = -J)
    (hvalue : Real.log (N/c0) = -I-J) : UpperWitness upper29 := by
  have hzero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have hw : N ≤ (1-‖(0 : ℂ)‖^2)*‖deriv H 0‖ := by simpa using hNval
  obtain ⟨f,hf,hfCap⟩ := upper_from_weighted_derivative hzero hH hN hcap hw
  have hlog : Real.log (c0/N) = -Real.log (N/c0) := by
    rw [Real.log_div (ne_of_gt hc0) (ne_of_gt hN), Real.log_div (ne_of_gt hN) (ne_of_gt hc0)]
    ring
  have h := green_identity22 henergy hvalue
  have hl : Real.log ((R/N)/AG) ≤ t29*q+rem+shape-E := by
    rw [raw_log_cap19 hR hR0 hc0 hN hAG hbase, hlog, h]
    linarith
  have hg := central_gain29 hq hrem hshape hE hl
  have hp : 0 < (R/N)/AG := div_pos (div_pos hR hN) hAG
  have hx : (R/N)/AG ≤ Real.exp (-gain29) := (Real.log_le_iff_le_exp hp).mp hg
  have hx' : R/N ≤ Real.exp (-gain29)*AG := (div_le_iff₀ hAG).mp hx
  have h1 : R/N ≤ AG*Real.exp (-gain29) := by simpa [mul_comm] using hx'
  have h2 : AG*Real.exp (-gain29) ≤ agHi*Real.exp (-gain29) :=
    mul_le_mul_of_nonneg_right hAGupper (le_of_lt (Real.exp_pos _))
  have h3 := mul_le_mul_of_nonneg_left exp_gain29 (show 0 ≤ agHi by unfold agHi; norm_num)
  have hu := lt_of_le_of_lt (le_trans h1 (le_trans h2 h3)) rational_upper29
  exact ⟨f,hf,fun r hr => le_trans (hfCap r hr) hu.le⟩

/-- In a regular flat chart, if each signed primitive has Lipschitz
    bound of one relative to the developing map, the combined perturbation
    cannot identify distinct points. Applies across edges whenever the
    three chartwise Lipschitz estimates have been established. -/
theorem primitive_secant29 {F V W X : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (x y : ℂ) (hv : ‖V x-V y‖ ≤ ‖F x-F y‖)
    (hw : ‖W x-W y‖ ≤ ‖F x-F y‖) (hx : ‖X x-X y‖ ≤ ‖F x-F y‖) :
    (1-3*t)*‖F x-F y‖ ≤ ‖primitiveDeform23 F V W X t x-primitiveDeform23 F V W X t y‖ := by
  let U : ℂ := (V x-V y)+(W x-W y)+(X x-X y)
  have hu : ‖U‖ ≤ 3*‖F x-F y‖ := by
    have h1 := norm_add_le (V x-V y) (W x-W y)
    have h2 := norm_add_le ((V x-V y)+(W x-W y)) (X x-X y)
    dsimp [U]
    linarith
  have hdiff : primitiveDeform23 F V W X t x-primitiveDeform23 F V W X t y =
      F x-F y+(t : ℂ)*U := by dsimp [primitiveDeform23, U]; ring
  have h := norm_add_le (primitiveDeform23 F V W X t x-primitiveDeform23 F V W X t y) (-((t : ℂ)*U))
  have he : primitiveDeform23 F V W X t x-primitiveDeform23 F V W X t y + -((t : ℂ)*U) = F x-F y := by rw [hdiff]; ring
  rw [he, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h
  have hmul := mul_le_mul_of_nonneg_left hu ht
  linarith

theorem primitive_injective29 {F V W X : ℂ → ℂ} {t : ℝ} {S : Set ℂ}
    (ht : 0 ≤ t) (ht1 : t < 1/3) (hf : Set.InjOn F S)
    (hv : ∀ x ∈ S, ∀ y ∈ S, ‖V x-V y‖ ≤ ‖F x-F y‖)
    (hw : ∀ x ∈ S, ∀ y ∈ S, ‖W x-W y‖ ≤ ‖F x-F y‖)
    (hx : ∀ x ∈ S, ∀ y ∈ S, ‖X x-X y‖ ≤ ‖F x-F y‖) :
    Set.InjOn (primitiveDeform23 F V W X t) S := by
  intro x hxs y hys he
  have h := primitive_secant29 ht x y (hv x hxs y hys) (hw x hxs y hys) (hx x hxs y hys)
  rw [he, sub_self, norm_zero] at h
  have hp : 0 < 1-3*t := by linarith
  have hn : ‖F x-F y‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖F x-F y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (not_lt_of_ge h) (mul_pos hp hpos)
  exact hf hxs hys (sub_eq_zero.mp (norm_eq_zero.mp hn))

#print axioms primitive_secant29
#print axioms primitive_injective29
#print axioms central_radius29
#print axioms log_central29
#print axioms central_gain29
#print axioms central_green_witness29
end BlochFresh
