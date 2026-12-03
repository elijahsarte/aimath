module

public import BlochFresh.GreenReferenceTransport53

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- A positive quadratic form controls the energy of a difference by
    twice the sum of the two separate energies. -/
theorem tensor_difference_bound54 (a b c x y u v : ℝ)
    (ha : 0 < a) (hd : 0 ≤ a*c-b^2) :
    tensorEnergy28 a b c (u-x) (v-y) ≤
      2*(tensorEnergy28 a b c u v+tensorEnergy28 a b c x y) := by
  have hp : 0 ≤ tensorEnergy28 a b c (u+x) (v+y) :=
    tensor_quadratic28 a b c (u+x) (v+y) ha hd
  have he : tensorEnergy28 a b c (u-x) (v-y)+tensorEnergy28 a b c (u+x) (v+y) =
      2*(tensorEnergy28 a b c u v+tensorEnergy28 a b c x y) := by
    unfold tensorEnergy28
    ring
  calc
    _ ≤ tensorEnergy28 a b c (u-x) (v-y)+tensorEnergy28 a b c (u+x) (v+y) :=
      le_add_of_nonneg_right hp
    _ = _ := he

/-- Exact finite-energy domination for the actual correction away from the
    singularities. Only the source and target radii are bounded below. -/
theorem reference_energy_bound54 (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : δ^2 ≤ referenceSq48 z) : actualDot45 referenceGreen48 referenceGreen48 z ≤ (δ^2)⁻¹ := by
  have hp : 0 < δ^2 := by positivity
  have hq : 0 < referenceSq48 z := lt_of_lt_of_le hp hz
  unfold actualDot45
  calc
    _ = (gradX44 referenceGreen48 z)^2+(gradY44 referenceGreen48 z)^2 := by ring
    _ = (referenceSq48 z)⁻¹ := reference_energy48 z hq
    _ ≤ _ := (inv_le_inv₀ hq hp).2 hz

/-- No global square-integrability of either singular Green function is
    needed. Bounded core correction gradient, radial separation on its
    complement and finite Jacobian mass imply genuine correction energy. -/
theorem green_correction_energy54 {G H K : ℂ → ℂ} {k δ ε M : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ M)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 P (K z))
    (hR : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt referenceGreen48 A z)
    (hJ : Integrable (fun z => realJacobian32 (fderiv ℝ K z)) (volume.restrict unitDisk))
    (hs : ∀ᵐ z ∂(volume.restrict unitDisk),
      actualDot45 (correction45 K referenceGreen48 referenceGreen48)
        (correction45 K referenceGreen48 referenceGreen48) z ≤ M ∨
      (δ^2 ≤ referenceSq48 z ∧ ε^2 ≤ referenceSq48 (K z)))
    (hm : AEStronglyMeasurable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48))
      (volume.restrict unitDisk)) :
    Integrable (actualEnergy45 G (correction45 K referenceGreen48 referenceGreen48))
      (volume.restrict unitDisk) := by
  let μ := volume.restrict unitDisk
  let C := (1+k)/(1-k)
  let U := correction45 K referenceGreen48 referenceGreen48
  let J := fun z : ℂ => realJacobian32 (fderiv ℝ K z)
  have hc : 0 ≤ C := div_nonneg (by linarith) (sub_nonneg.mpr hk1.le)
  let : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hi : Integrable (fun z => 2*C*(M+(δ^2)⁻¹)+(2*(ε^2)⁻¹)*J z) μ :=
    (integrable_const (2*C*(M+(δ^2)⁻¹))).add (hJ.const_mul (2*(ε^2)⁻¹))
  apply hi.mono' hm
  filter_upwards [h, factor_green_positive33 h, factor_green_sharp34 h hb hk hk1,
    green_correction_split45 h referenceGreen48 referenceGreen48 hg hR,
    factor_pullback_pair36 h, hs] with z hz hp hsharp hsplit hpair hregion
  let a := (greenEntries32 (fderiv ℝ G z)).1
  let b := (greenEntries32 (fderiv ℝ G z)).2.1
  let c := (greenEntries32 (fderiv ℝ G z)).2.2
  let x := gradX44 referenceGreen48 z
  let y := gradY44 referenceGreen48 z
  let u := gradX44 U z
  let v := gradY44 U z
  have hd : 0 ≤ a*c-b^2 := by
    change 0 ≤ (greenEntries32 (fderiv ℝ G z)).1*(greenEntries32 (fderiv ℝ G z)).2.2-
      (greenEntries32 (fderiv ℝ G z)).2.1^2
    rw [hp.2]
    norm_num
  have hpos : 0 ≤ tensorEnergy28 a b c u v := tensor_quadratic28 _ _ _ _ _ hp.1 hd
  have hj : 0 ≤ J z := by
    obtain ⟨D,_,hD,_,hdet,_,_,_⟩ := hz
    unfold J
    rw [hD.fderiv]
    exact hdet.le
  have hupper (s t : ℝ) : tensorEnergy28 a b c s t ≤ C*(s^2+t^2) := by
    have he := (hsharp s t).2
    change (1-k)*tensorEnergy28 a b c s t ≤ (1+k)*(s^2+t^2) at he
    dsimp [C]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr hk1)).2
    nlinarith only [he]
  have hδn : 0 ≤ (δ^2)⁻¹ := by positivity
  have hεn : 0 ≤ (ε^2)⁻¹ := by positivity
  change ‖tensorEnergy28 a b c u v‖ ≤ 2*C*(M+(δ^2)⁻¹)+(2*(ε^2)⁻¹)*J z
  rw [Real.norm_eq_abs,abs_of_nonneg hpos]
  rcases hregion with hcore|houter
  · change u*u+v*v ≤ M at hcore
    have hu : tensorEnergy28 a b c u v ≤ C*M := by
      calc
        _ ≤ C*(u^2+v^2) := hupper u v
        _ ≤ C*M := mul_le_mul_of_nonneg_left (by nlinarith only [hcore]) hc
    nlinarith only [hu,mul_nonneg hc hM,mul_nonneg hc hδn,mul_nonneg hεn hj]
  · have hr := reference_energy_bound54 z δ hδ houter.1
    have ht := reference_energy_bound54 (K z) ε hε houter.2
    change x*x+y*y ≤ (δ^2)⁻¹ at hr
    have hsource : tensorEnergy28 a b c x y ≤ C*(δ^2)⁻¹ :=
      (hupper x y).trans (mul_le_mul_of_nonneg_left (by nlinarith only [hr]) hc)
    have hx : x+u = pullX42 K (gradX44 referenceGreen48) (gradY44 referenceGreen48) z := hsplit.1
    have hy : y+v = pullY42 K (gradX44 referenceGreen48) (gradY44 referenceGreen48) z := hsplit.2
    have heq : tensorEnergy28 a b c (x+u) (y+v) =
        J z*actualDot45 referenceGreen48 referenceGreen48 (K z) := by
      have he : ∀ p q : ℝ, tensorEnergy28 a b c p q = tensorMixed28 a b c p q p q := by
        intros
        unfold tensorEnergy28 tensorMixed28
        ring
      rw [he,hx,hy]
      exact hpair (gradX44 referenceGreen48 (K z)) (gradY44 referenceGreen48 (K z))
        (gradX44 referenceGreen48 (K z)) (gradY44 referenceGreen48 (K z))
    have htarget : tensorEnergy28 a b c (x+u) (y+v) ≤ J z*(ε^2)⁻¹ :=
      heq.le.trans (mul_le_mul_of_nonneg_left ht hj)
    have hdiff := tensor_difference_bound54 a b c x y (x+u) (y+v) hp.1 hd
    have hu : (x+u)-x = u := by ring
    have hv : (y+v)-y = v := by ring
    rw [hu,hv] at hdiff
    nlinarith only [hdiff,hsource,htarget,mul_nonneg hc hM]

#print axioms tensor_difference_bound54
#print axioms reference_energy_bound54
#print axioms green_correction_energy54
end BlochFresh
