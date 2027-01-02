module

public import BlochFresh.LocalizedGreen37

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Cauchy inequality for an integrated nonnegative quadratic, including
    the zero-energy test case. -/
theorem green_poly_square38 (E M D : ℝ) (hd : 0 ≤ D)
    (h : ∀ s : ℝ, 0 ≤ E-2*s*M+s^2*D) : M^2 ≤ E*D := by
  rcases eq_or_lt_of_le hd with hz | hp
  · have hd0 : D = 0 := hz.symm
    have hm : M = 0 := by
      by_contra hn
      have hn' : 2*M ≠ 0 := mul_ne_zero (by norm_num) hn
      have he : 2*((E+1)/(2*M))*M = E+1 := by
        calc
          _ = ((2*M)*(E+1))/(2*M) := by ring
          _ = _ := by rw [mul_div_cancel_left₀ _ hn']
      have hh := h ((E+1)/(2*M))
      rw [hd0,he] at hh
      linarith
    simp [hd0,hm]
  · exact (div_le_iff₀ hp).mp (BlochStructural.residual_energy E M D hp h)

/-- Integrate the quadratic before applying Cauchy; the trial denominator
    need not be strictly positive. -/
theorem green_integral_square38 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E M D : α → ℝ)
    (hE : Integrable E μ) (hM : Integrable M μ) (hD : Integrable D μ)
    (hd : ∀ᵐ z ∂μ, 0 ≤ D z)
    (hpos : ∀ s : ℝ, ∀ᵐ z ∂μ, 0 ≤ E z-2*s*M z+s^2*D z) :
    (∫ z, M z ∂μ)^2 ≤ (∫ z, E z ∂μ)*(∫ z, D z ∂μ) := by
  apply green_poly_square38 _ _ _ (integral_nonneg_of_ae hd)
  intro s
  have hM' : Integrable (fun z => (2*s)*M z) μ := hM.const_mul (2*s)
  have hD' : Integrable (fun z => s^2*D z) μ := hD.const_mul (s^2)
  have h := integral_nonneg_of_ae (hpos s)
  have hadd : (∫ z, E z-2*s*M z+s^2*D z ∂μ) =
      (∫ z, E z-2*s*M z ∂μ)+(∫ z, s^2*D z ∂μ) := integral_add (hE.sub hM') hD'
  have hsub : (∫ z, E z-2*s*M z ∂μ) =
      (∫ z, E z ∂μ)-(∫ z, 2*s*M z ∂μ) := integral_sub hE hM'
  have hm : (∫ z, 2*s*M z ∂μ) = 2*s*(∫ z, M z ∂μ) := by rw [integral_const_mul]
  have he : (∫ z, s^2*D z ∂μ) = s^2*(∫ z, D z ∂μ) := by rw [integral_const_mul]
  rw [hadd,hsub,hm,he] at h
  exact h

/-- Mixed Dirichlet pairing is continuous in the energy seminorm. -/
theorem green_mixed_square38 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c x y u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (x z) (y z)) μ)
    (hM : Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z)) μ)
    (hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ) :
    (∫ z, tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z) ∂μ)^2 ≤
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (x z) (y z) ∂μ)*
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) := by
  apply green_integral_square38 μ _ _ _ hE hM hD
  · filter_upwards [ha,hd] with z hza hzd
    exact tensor_quadratic28 _ _ _ _ _ hza hzd
  · intro s
    filter_upwards [ha,hd] with z hza hzd
    exact tensor_trial_point28 _ _ _ _ _ _ _ s hza hzd

/-- The singular reference is controlled by its weighted forcing energy,
    not its global Euclidean squared norm. -/
theorem green_forcing_square38 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (hW : Integrable (fun z => (a z+c z-2)*((r z)^2+(s z)^2)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ) :
    (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ)^2 ≤
      (∫ z, (a z+c z-2)*((r z)^2+(s z)^2) ∂μ)*
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) := by
  apply green_integral_square38 μ _ _ _ hW hF hD
  · filter_upwards [ha,hd] with z hza hzd
    have hn : 0 ≤ a z*c z-(b z)^2 := by rw [hzd]; norm_num
    exact tensor_quadratic28 _ _ _ _ _ hza hn
  · intro t
    filter_upwards [ha,hd] with z hza hzd
    have h := green_forcing_completion35 (a z) (b z) (c z) (r z) (s z)
      (-t*u z) (-t*v z) hza hzd
    calc
      0 ≤ tensorEnergy28 (a z) (b z) (c z) (-t*u z) (-t*v z) +
          2*tensorForcing30 (a z) (b z) (c z) (r z) (s z) (-t*u z) (-t*v z) +
          (a z+c z-2)*((r z)^2+(s z)^2) := h
      _ = _ := by
        unfold tensorEnergy28 tensorForcing30 tensorMixed28
        ring

/-- If a weak test leaves an energy error D, its self-test residual is
    quantitatively controlled. A and F are the mixed and forcing error
    pairings of that same test difference. -/
theorem green_weak_error38 (E W D A F R : ℝ)
    (ha : A^2 ≤ E*D) (hf : F^2 ≤ W*D) (hr : R = A+F) :
    R^2 ≤ 2*(E+W)*D := by
  rw [hr]
  nlinarith only [ha,hf,sq_nonneg (A-F)]

#print axioms green_poly_square38
#print axioms green_integral_square38
#print axioms green_mixed_square38
#print axioms green_forcing_square38
#print axioms green_weak_error38
end BlochFresh
