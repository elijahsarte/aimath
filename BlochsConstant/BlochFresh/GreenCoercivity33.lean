module

public import BlochFresh.FactorTensor32

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Positivity and determinant one of the actual Green coefficient tensor. -/
def GreenPositive33 (T : ℝ × ℝ × ℝ) : Prop :=
  0 < T.1 ∧ T.1*T.2.2-T.2.1^2 = 1

theorem green_positive33 (D : ℂ →L[ℝ] ℂ) (hd : 0 < realJacobian32 D) :
    GreenPositive33 (greenEntries32 D) := by
  unfold realJacobian32 at hd
  exact green_tensor_entries28 (D 1).re (D Complex.I).re (D 1).im (D Complex.I).im hd

/-- The trace of det(D) D⁻¹D⁻ᵀ is controlled by the Beltrami ratio. -/
theorem green_trace33 (p q r s k : ℝ) (hd : 0 < p*s-q*r)
    (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : (p-s)^2+(r+q)^2 ≤ k^2*((p+s)^2+(r-q)^2)) :
    (s^2+q^2)/(p*s-q*r)+(r^2+p^2)/(p*s-q*r) ≤ 2*(1+k^2)/(1-k^2) := by
  have hp : 0 < 1-k^2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith)]
  rw [← add_div]
  apply (div_le_div_iff₀ hd hp).2
  nlinarith only [hb]

/-- The two complex derivative combinations have the real-coordinate
    squared norms required by the trace calculation. -/
theorem green_trace_derivative33 (D : ℂ →L[ℝ] ℂ) (k : ℝ)
    (hd : 0 < realJacobian32 D) (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ‖D 1+Complex.I*D Complex.I‖ ≤ k*‖D 1-Complex.I*D Complex.I‖) :
    (greenEntries32 D).1+(greenEntries32 D).2.2 ≤ 2*(1+k^2)/(1-k^2) := by
  have hs : ‖D 1+Complex.I*D Complex.I‖^2 ≤ (k*‖D 1-Complex.I*D Complex.I‖)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb)
      (add_nonneg (mul_nonneg hk (norm_nonneg (D 1-Complex.I*D Complex.I))) (norm_nonneg (D 1+Complex.I*D Complex.I)))]
  have hplus : ‖D 1+Complex.I*D Complex.I‖^2 =
      ((D 1).re-(D Complex.I).im)^2+((D 1).im+(D Complex.I).re)^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hminus : ‖D 1-Complex.I*D Complex.I‖^2 =
      ((D 1).re+(D Complex.I).im)^2+((D 1).im-(D Complex.I).re)^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [mul_pow,hplus,hminus] at hs
  unfold realJacobian32 at hd
  exact green_trace33 _ _ _ _ k hd hk hk1 hs

/-- Pointwise coercivity: det(T)=1 and the trace give a uniform lower
    energy bound. This deliberately uses a conservative trace estimate,
    rather than requiring a separate spectral decomposition theorem. -/
theorem green_energy_trace33 (a b c x y : ℝ) (hd : a*c-b^2 = 1) :
    x^2+y^2 ≤ (a+c)*tensorEnergy28 a b c x y := by
  have he : (a+c)*tensorEnergy28 a b c x y-(a*c-b^2)*(x^2+y^2) =
      (a*x+b*y)^2+(b*x+c*y)^2 := by
    unfold tensorEnergy28
    ring
  rw [hd,one_mul] at he
  linarith [sq_nonneg (a*x+b*y),sq_nonneg (b*x+c*y)]

/-- The actual coordinate-change tensor is positive a.e., and the raw
    tensor agrees with it and inherits its positivity. -/
theorem factor_green_positive33 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K) :
    ∀ᵐ z ∂(volume.restrict unitDisk), GreenPositive33 (greenEntries32 (fderiv ℝ G z)) := by
  filter_upwards [h,factor_tensor_ae32 h] with z hz he
  obtain ⟨D,_,hD,_,hd,_,_,_⟩ := hz
  rw [he,hD.fderiv]
  exact green_positive33 D hd

/-- Raw a.e. distortion and the same Stoilow derivative data imply the
    trace bound for the actual coefficient field, with no unrelated
    ellipticity premise. -/
theorem factor_green_trace33 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      (greenEntries32 (fderiv ℝ G z)).1+(greenEntries32 (fderiv ℝ G z)).2.2 ≤ 2*(1+k^2)/(1-k^2) := by
  filter_upwards [h,hb] with z hz hzB
  obtain ⟨D,E,_,hE,hd,hc,h1,hi⟩ := hz
  obtain ⟨V,hV,hB⟩ := hzB
  have he : E = V := hE.fderiv.symm.trans hV.fderiv
  rw [← he] at hB
  have hdet : realJacobian32 E = (deriv H (K z)).re^2*realJacobian32 D+
      (deriv H (K z)).im^2*realJacobian32 D := by
    unfold realJacobian32
    rw [h1,hi]
    simp only [Complex.mul_re,Complex.mul_im]
    ring
  have hpos : 0 < realJacobian32 E := by
    rw [hdet,← add_mul]
    exact mul_pos hc hd
  rw [hE.fderiv]
  exact green_trace_derivative33 E k hpos hk hk1 hB

/-- Explicit coercivity for all vectors at almost every point of the
    actual raw deformation, obtained from the trace and determinant. -/
theorem factor_green_coercive33 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) :
    ∀ᵐ z ∂(volume.restrict unitDisk), ∀ x y : ℝ,
      x^2+y^2 ≤ (2*(1+k^2)/(1-k^2))*tensorEnergy28
        (greenEntries32 (fderiv ℝ G z)).1 (greenEntries32 (fderiv ℝ G z)).2.1
        (greenEntries32 (fderiv ℝ G z)).2.2 x y := by
  filter_upwards [factor_green_positive33 h,factor_green_trace33 h hb hk hk1] with z hp ht
  intro x y
  let T := greenEntries32 (fderiv ℝ G z)
  have hd : T.1*T.2.2-T.2.1^2 = 1 := hp.2
  have ha : 0 < T.1 := hp.1
  have hn : 0 ≤ T.1*T.2.2-T.2.1^2 := by rw [hd]; norm_num
  have hE : 0 ≤ tensorEnergy28 T.1 T.2.1 T.2.2 x y :=
    tensor_quadratic28 T.1 T.2.1 T.2.2 x y ha hn
  have htr : T.1+T.2.2 ≤ 2*(1+k^2)/(1-k^2) := ht
  exact (green_energy_trace33 T.1 T.2.1 T.2.2 x y hd).trans
    (mul_le_mul_of_nonneg_right htr hE)

/-- Actual raw tensor coefficients, not independent a,b,c witnesses,
    now suffice for the quantitative weak trial bound. Integrability
    and the weak equation remain explicit analytic obligations. -/
theorem factor_green_trial33 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (x y rx ry u v : ℂ → ℝ)
    (hE : Integrable (fun z => tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (x z) (y z)) (volume.restrict unitDisk))
    (hM : Integrable (fun z => tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (x z) (y z) (u z) (v z)) (volume.restrict unitDisk))
    (hD : Integrable (fun z => tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z)) (volume.restrict unitDisk))
    (hd : 0 < (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z) ∂(volume.restrict unitDisk)))
    (hw : (∫ z, tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (x z) (y z) (u z) (v z) ∂(volume.restrict unitDisk)) =
      -(∫ z, tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (rx z) (ry z) (u z) (v z) ∂(volume.restrict unitDisk))) :
    (∫ z, tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (rx z) (ry z) (u z) (v z) ∂(volume.restrict unitDisk))^2 /
      (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z) ∂(volume.restrict unitDisk)) ≤
      (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (x z) (y z) ∂(volume.restrict unitDisk)) := by
  let a := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).1
  let b := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.1
  let c := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.2
  have ha : ∀ᵐ z ∂(volume.restrict unitDisk), 0 < a z := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.1
  have hc : ∀ᵐ z ∂(volume.restrict unitDisk), 0 ≤ a z*c z-(b z)^2 := by
    filter_upwards [factor_green_positive33 h] with z hz
    change 0 ≤ (greenEntries32 (fderiv ℝ G z)).1*(greenEntries32 (fderiv ℝ G z)).2.2-(greenEntries32 (fderiv ℝ G z)).2.1^2
    rw [hz.2]
    norm_num
  exact tensor_forcing_energy30 (volume.restrict unitDisk) a b c x y rx ry u v ha hc hE hM hD hd hw

#print axioms green_positive33
#print axioms green_trace33
#print axioms green_trace_derivative33
#print axioms green_energy_trace33
#print axioms factor_green_positive33
#print axioms factor_green_trace33
#print axioms factor_green_coercive33
#print axioms factor_green_trial33
end BlochFresh
