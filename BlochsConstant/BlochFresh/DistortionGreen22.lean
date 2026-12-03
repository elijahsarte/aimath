module

public import BlochFresh.ShearGluing21

@[expose] public section
noncomputable section
namespace BlochFresh

/-- If the linear coefficient has modulus at least one and the squared
    antilinear coefficient is at most t², the Beltrami modulus is at most t.
    The 27 exact face computations verify the hypotheses in the flat frame. -/
theorem beltrami_bound22 {a b t : ℝ} (ha : 1 ≤ a)
    (ht : 0 ≤ t) (hs : b^2 ≤ t^2) : b/a ≤ t := by
  have hba : b ≤ t := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < b+t by linarith)
    nlinarith
  have hp : 0 < a := by linarith
  apply (div_le_iff₀ hp).mpr
  have h := mul_nonneg ht (sub_nonneg.mpr ha)
  nlinarith

/-- Monotonicity of the distortion ratio, avoiding any claim that the
    finite matrix computation constructs the global quasiregular map. -/
theorem distortion_bound22 {m t : ℝ} (hm : m ≤ t) (ht : t < 1) :
    (1+m)/(1-m) ≤ (1+t)/(1-t) := by
  have h1 : 0 < 1-m := by linarith
  have h2 : 0 < 1-t := by linarith
  apply (div_le_div_iff₀ h1 h2).mpr
  nlinarith

theorem distortion_number22 : (1+t15)/(1-t15) < (1000329/1000000 : ℝ) := by
  unfold t15
  norm_num

/-- Scalar consequences of the two weak Green tests. Here L is the value
    at zero of the regular Green difference, I the comparison integral,
    E the nonnegative energy, and J the mixed term. These are identities
    of the same deformation, not independently chosen parameters. -/
theorem green_identity22 {L I E J : ℝ} (henergy : E = -J)
    (hvalue : L = -I-J) : L = -I+E := by linarith

/-- The raw-map witness follows from the comparison integral, energy test,
    and value test, rather than assuming the final logarithmic estimate. -/
theorem raw_green_witness22 {H : ℂ → ℂ} {R R0 c0 N q rem shape E I J : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hR : 0 < R) (hR0 : 0 < R0)
    (hc0 : 0 < c0) (hN : 0 < N) (hNval : N ≤ ‖deriv H 0‖)
    (hcap : RadiusCap H R) (hAG : 0 < AG) (hAGupper : AG ≤ agHi)
    (hbase : R0 = AG*c0) (hq : q ≤ -2022/1000000)
    (hrem : rem ≤ (301/100 : ℝ)*Real.log 5*t15^2)
    (hshape : shape ≤ (113/100 : ℝ)*t15^2) (hE : 0 ≤ E)
    (hgeom : Real.log (R/R0) ≤ shape)
    (hI : I ≤ t15*q+rem) (henergy : E = -J)
    (hvalue : Real.log (N/c0) = -I-J) : UpperWitness upper15 := by
  have hlog : Real.log (c0/N) = -Real.log (N/c0) := by
    rw [Real.log_div (ne_of_gt hc0) (ne_of_gt hN), Real.log_div (ne_of_gt hN) (ne_of_gt hc0)]
    ring
  have h := green_identity22 henergy hvalue
  apply raw_three_axis_witness19 hH hR hR0 hc0 hN hNval hcap hAG hAGupper
    hbase hq hrem hshape hE hgeom
  rw [hlog, h]
  linarith

#print axioms beltrami_bound22
#print axioms distortion_bound22
#print axioms distortion_number22
#print axioms green_identity22
#print axioms raw_green_witness22
end BlochFresh
