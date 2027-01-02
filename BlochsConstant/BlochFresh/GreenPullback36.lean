module

public import BlochFresh.GreenResidual35

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Pullback of the Euclidean Dirichlet pairing by an orientation-preserving
    real derivative. Both test gradients must be pulled back by its transpose. -/
theorem green_pullback_pair36 (p q r s x y u v : ℝ) (hd : 0 < p*s-q*r) :
    tensorMixed28 ((s^2+q^2)/(p*s-q*r)) (-(s*r+q*p)/(p*s-q*r))
      ((r^2+p^2)/(p*s-q*r)) (p*x+r*y) (q*x+s*y) (p*u+r*v) (q*u+s*v) =
      (p*s-q*r)*(x*u+y*v) := by
  unfold tensorMixed28
  calc
    _ = ((p*s-q*r)*((p*s-q*r)*(x*u+y*v)))/(p*s-q*r) := by ring
    _ = _ := by rw [mul_div_cancel_left₀ _ (ne_of_gt hd)]

/-- The coefficient on the left is computed from the raw map G, but the
    gradients and Jacobian are those of the actual factor chart K. -/
theorem factor_pullback_pair36 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K) :
    ∀ᵐ z ∂(volume.restrict unitDisk), ∀ x y u v : ℝ,
      tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
        (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
        ((fderiv ℝ K z 1).re*x+(fderiv ℝ K z 1).im*y)
        ((fderiv ℝ K z Complex.I).re*x+(fderiv ℝ K z Complex.I).im*y)
        ((fderiv ℝ K z 1).re*u+(fderiv ℝ K z 1).im*v)
        ((fderiv ℝ K z Complex.I).re*u+(fderiv ℝ K z Complex.I).im*v) =
        realJacobian32 (fderiv ℝ K z)*(x*u+y*v) := by
  filter_upwards [h,factor_tensor_ae32 h] with z hz he
  obtain ⟨D,E,hD,_,hd,_,_,_⟩ := hz
  intro x y u v
  rw [he,hD.fderiv]
  unfold realJacobian32 at hd
  unfold greenEntries32 realJacobian32
  exact green_pullback_pair36 _ _ _ _ x y u v hd

/-- Integral pullback for explicit Cartesian fields. The area formula is
    separated from the algebra, so it cannot be replaced by an unrelated
    scalar witness. The fields can be instantiated by target gradients
    evaluated at K z. No chain rule or area formula is assumed here. -/
theorem factor_pullback_integral36 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (x y u v : ℂ → ℝ) :
    (∫ z, tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
        (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
        ((fderiv ℝ K z 1).re*x z+(fderiv ℝ K z 1).im*y z)
        ((fderiv ℝ K z Complex.I).re*x z+(fderiv ℝ K z Complex.I).im*y z)
        ((fderiv ℝ K z 1).re*u z+(fderiv ℝ K z 1).im*v z)
        ((fderiv ℝ K z Complex.I).re*u z+(fderiv ℝ K z Complex.I).im*v z)
        ∂(volume.restrict unitDisk)) =
    (∫ z, realJacobian32 (fderiv ℝ K z)*(x z*u z+y z*v z) ∂(volume.restrict unitDisk)) := by
  apply integral_congr_ae
  filter_upwards [factor_pullback_pair36 h] with z hz
  exact hz (x z) (y z) (u z) (v z)

/-- Subtract the reference equation from the pulled-back equation. The
    test has the same right hand side in both equations. This lemma applies
    to smooth tests and, once density/trace is supplied, to the correction. -/
theorem weak_correction_subtract36 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v x y : α → ℝ) {R : ℝ}
    (hM : Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z)) μ)
    (hN : Integrable (fun z => r z*x z+s z*y z) μ)
    (hraw : (∫ z, tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (x z) (y z) ∂μ) = R)
    (href : (∫ z, r z*x z+s z*y z ∂μ) = R) :
    (∫ z, tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z) ∂μ) =
      -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z) ∂μ) := by
  let M := fun z => tensorMixed28 (a z) (b z) (c z) (u z) (v z) (x z) (y z)
  let F := fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (x z) (y z)
  let N := fun z => r z*x z+s z*y z
  have hM' : Integrable M μ := hM
  have hF' : Integrable F μ := hF
  have hN' : Integrable N μ := hN
  have he : (∫ z, tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (x z) (y z) ∂μ) =
      (∫ z, M z+F z+N z ∂μ) := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [M,F,N,tensorForcing30,tensorMixed28]
    ring
  have hadd : (∫ z, M z+F z+N z ∂μ) = (∫ z, M z+F z ∂μ)+(∫ z, N z ∂μ) :=
    integral_add (hM'.add hF') hN'
  have hsum : (∫ z, M z+F z ∂μ) = (∫ z, M z ∂μ)+(∫ z, F z ∂μ) :=
    integral_add hM' hF'
  rw [he,hadd,hsum] at hraw
  change (∫ z, N z ∂μ) = R at href
  change (∫ z, M z ∂μ) = -(∫ z, F z ∂μ)
  linarith

/-- Extend a sequence of admissible weak tests to a limit test. The two
    convergence statements are analytic obligations, for example from
    density in the Dirichlet space and continuity of both pairings. -/
theorem weak_test_limit36 (M F : ℕ → ℝ) (m f : ℝ)
    (hm : Tendsto M atTop (𝓝 m)) (hf : Tendsto F atTop (𝓝 f))
    (hw : ∀ n, M n = -F n) : m = -f := by
  have h : Tendsto (fun n => M n+F n) atTop (𝓝 (m+f)) := hm.add hf
  have he : (fun n => M n+F n) = (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    rw [hw n]
    ring
  rw [he] at h
  have hz : m+f = 0 := tendsto_nhds_unique h tendsto_const_nhds
  linarith

/-- Combine density of weak tests with the established inverse-metric
    estimate. The limit pairings are the actual self-energy and forcing,
    rather than freely chosen scalar parameters. -/
theorem green_self_from_test_limit36 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ) {C : ℝ}
    (ha : ∀ᵐ z ∂μ, 0 < a z)
    (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (ht : ∀ᵐ z ∂μ, a z+c z-2 ≤ C)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hN : Integrable (fun z => (r z)^2+(s z)^2) μ)
    (M F : ℕ → ℝ)
    (hm : Tendsto M atTop (𝓝 (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)))
    (hf : Tendsto F atTop (𝓝 (∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ)))
    (hw : ∀ n, M n = -F n) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      C*(∫ z, (r z)^2+(s z)^2 ∂μ) :=
  green_self_energy35 μ a b c r s u v ha hd ht hE hF hN (weak_test_limit36 M F _ _ hm hf hw)

#print axioms green_pullback_pair36
#print axioms factor_pullback_pair36
#print axioms factor_pullback_integral36
#print axioms weak_correction_subtract36
#print axioms weak_test_limit36
#print axioms green_self_from_test_limit36
end BlochFresh
