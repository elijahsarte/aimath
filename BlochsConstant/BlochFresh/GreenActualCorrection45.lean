module

public import BlochFresh.GreenActualTransport44

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BlochFresh

def correction45 (K : ℂ → ℂ) (g R : ℂ → ℝ) : ℂ → ℝ := fun z => g (K z)-R z

/-- The correction is defined by subtraction, not chosen as an unrelated
    vector field. Its real derivative is the difference of actual derivatives. -/
theorem green_correction_deriv45 {K : ℂ → ℂ} {g R : ℂ → ℝ} {z : ℂ}
    (D : ℂ →L[ℝ] ℂ) (P A : ℂ →L[ℝ] ℝ)
    (hD : HasFDerivAt K D z) (hP : HasFDerivAt g P (K z))
    (hA : HasFDerivAt R A z) :
    HasFDerivAt (correction45 K g R) (P.comp D-A) z := by
  exact (hP.comp z hD).sub hA

/-- No separate differentiability assumption on the correction is needed. -/
theorem green_correction_split45 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (g R : ℂ → ℝ)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt g P (K z))
    (hR : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt R A z) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      gradX44 R z+gradX44 (correction45 K g R) z = pullX42 K (gradX44 g) (gradY44 g) z ∧
      gradY44 R z+gradY44 (correction45 K g R) z = pullY42 K (gradX44 g) (gradY44 g) z := by
  apply green_actual_split44 h g R (correction45 K g R) hg
  filter_upwards [h,hg,hR] with z hz hp hr
  obtain ⟨D,_,hD,_,_,_,_,_⟩ := hz
  obtain ⟨P,hP⟩ := hp
  obtain ⟨A,hA⟩ := hr
  refine ⟨A,P.comp D-A,hA,green_correction_deriv45 D P A hD hP hA,?_⟩
  filter_upwards with w
  unfold correction45
  ring

def actualMixed45 (G : ℂ → ℂ) (f j : ℂ → ℝ) (z : ℂ) : ℝ :=
  tensorMixed28 (greenEntries32 (fderiv ℝ G z)).1
    (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
    (gradX44 f z) (gradY44 f z) (gradX44 j z) (gradY44 j z)

def actualEnergy45 (G : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
    (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
    (gradX44 f z) (gradY44 f z)

def actualForcing45 (G : ℂ → ℂ) (f j : ℂ → ℝ) (z : ℂ) : ℝ :=
  tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
    (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2
    (gradX44 f z) (gradY44 f z) (gradX44 j z) (gradY44 j z)

def actualDot45 (f j : ℂ → ℝ) (z : ℂ) : ℝ :=
  gradX44 f z*gradX44 j z+gradY44 f z*gradY44 j z

/-- The true composed test has its Jacobian-weighted target energy a.e.
    This is a pointwise identity, stronger than equality of total integrals. -/
theorem green_actual_energy_ae45 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ψ : ℂ → ℝ)
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z)) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      actualEnergy45 G (fun w => ψ (K w)) z =
        realJacobian32 (fderiv ℝ K z)*actualDot45 ψ ψ (K z) := by
  filter_upwards [factor_gradient_chain43 h ψ hψ,factor_pullback_pair36 h] with z hz hp
  change gradX44 (fun w => ψ (K w)) z = pullX42 K (gradX44 ψ) (gradY44 ψ) z ∧
    gradY44 (fun w => ψ (K w)) z = pullY42 K (gradX44 ψ) (gradY44 ψ) z at hz
  unfold actualEnergy45 actualDot45
  rw [hz.1,hz.2]
  have he : ∀ a b c u v : ℝ, tensorEnergy28 a b c u v = tensorMixed28 a b c u v u v := by
    intros
    unfold tensorEnergy28 tensorMixed28
    ring
  rw [he]
  exact hp (gradX44 ψ (K z)) (gradY44 ψ (K z)) (gradX44 ψ (K z)) (gradY44 ψ (K z))

/-- Transport actual integrability, rather than inferring it from an integral
    equality (which would also allow two undefined Bochner integrals). -/
theorem green_actual_energy_integrable45 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ψ : ℂ → ℝ)
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z))
    (hi : Integrable (fun z => realJacobian32 (fderiv ℝ K z)*actualDot45 ψ ψ (K z))
      (volume.restrict unitDisk)) :
    Integrable (actualEnergy45 G (fun w => ψ (K w))) (volume.restrict unitDisk) := by
  apply hi.congr
  filter_upwards [green_actual_energy_ae45 h ψ hψ] with z hz
  exact hz.symm

/-- Euclidean test-gradient integrability follows from the genuine
    transported energy and sharp inverse ellipticity. -/
theorem green_actual_gradient_integrable45 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) (ψ : ℂ → ℝ)
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z))
    (hi : Integrable (fun z => realJacobian32 (fderiv ℝ K z)*actualDot45 ψ ψ (K z))
      (volume.restrict unitDisk))
    (hm : AEStronglyMeasurable (actualDot45 (fun w => ψ (K w)) (fun w => ψ (K w)))
      (volume.restrict unitDisk)) :
    Integrable (actualDot45 (fun w => ψ (K w)) (fun w => ψ (K w)))
      (volume.restrict unitDisk) := by
  apply green_energy_integrable41 (volume.restrict unitDisk) _
    (actualEnergy45 G (fun w => ψ (K w))) ((1+k)/(1-k))
    (green_actual_energy_integrable45 h ψ hψ hi) hm
  filter_upwards [factor_green_sharp34 h hb hk hk1] with z hz
  let x := gradX44 (fun w => ψ (K w)) z
  let y := gradY44 (fun w => ψ (K w)) z
  let E := actualEnergy45 G (fun w => ψ (K w)) z
  change 0 ≤ x*x+y*y ∧ x*x+y*y ≤ ((1+k)/(1-k))*E
  constructor
  · nlinarith only [sq_nonneg x,sq_nonneg y]
  · have hp : 0 < 1-k := sub_pos.mpr hk1
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).2
    have he : (1-k)*(x^2+y^2) ≤ (1+k)*E := (hz x y).1
    calc
      (x*x+y*y)*(1-k) = (1-k)*(x^2+y^2) := by ring
      _ ≤ _ := he

/-- The weak equation for the genuine scalar correction and genuine composed
    test. Only the area and Green identities and integrability remain inputs. -/
theorem green_actual_weak45 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (g R ψ : ℂ → ℝ) (C : ℝ)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt g P (K z))
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z))
    (hR : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ A : ℂ →L[ℝ] ℝ, HasFDerivAt R A z)
    (harea : (∫ z, realJacobian32 (fderiv ℝ K z)*actualDot45 g ψ (K z) ∂(volume.restrict unitDisk)) =
      (∫ z, actualDot45 g ψ z ∂(volume.restrict unitDisk)))
    (htarget : (∫ z, actualDot45 g ψ z ∂(volume.restrict unitDisk)) = C)
    (href : (∫ z, actualDot45 R (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) = C)
    (hN : Integrable (actualDot45 R (fun w => ψ (K w))) (volume.restrict unitDisk))
    (hM : Integrable (actualMixed45 G (correction45 K g R) (fun w => ψ (K w))) (volume.restrict unitDisk))
    (hF : Integrable (actualForcing45 G R (fun w => ψ (K w))) (volume.restrict unitDisk)) :
    (∫ z, actualMixed45 G (correction45 K g R) (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) =
      -(∫ z, actualForcing45 G R (fun w => ψ (K w)) z ∂(volume.restrict unitDisk)) := by
  let μ := volume.restrict unitDisk
  let a := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).1
  let b := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.1
  let c := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.2
  let r := gradX44 R
  let s := gradY44 R
  let u := gradX44 (correction45 K g R)
  let v := gradY44 (correction45 K g R)
  let X := gradX44 (fun w => ψ (K w))
  let Y := gradY44 (fun w => ψ (K w))
  have hp : (∫ z, tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (X z) (Y z) ∂μ) =
      (∫ z, actualMixed45 G (fun w => g (K w)) (fun w => ψ (K w)) z ∂μ) := by
    apply integral_congr_ae
    filter_upwards [green_correction_split45 h g R hg hR,factor_gradient_chain43 h g hg] with z hz hw
    change gradX44 (fun w => g (K w)) z = pullX42 K (gradX44 g) (gradY44 g) z ∧
      gradY44 (fun w => g (K w)) z = pullY42 K (gradX44 g) (gradY44 g) z at hw
    change tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (X z) (Y z) =
      tensorMixed28 (a z) (b z) (c z) (gradX44 (fun w => g (K w)) z)
        (gradY44 (fun w => g (K w)) z) (X z) (Y z)
    have hx : r z+u z = gradX44 (fun w => g (K w)) z := hz.1.trans hw.1.symm
    have hy : s z+v z = gradY44 (fun w => g (K w)) z := hz.2.trans hw.2.symm
    rw [hx,hy]
  have hraw : (∫ z, tensorMixed28 (a z) (b z) (c z) (r z+u z) (s z+v z) (X z) (Y z) ∂μ) = C :=
    hp.trans ((green_actual_pair44 h g ψ hg hψ harea).trans htarget)
  exact weak_correction_subtract36 μ a b c r s u v X Y hM hF hN hraw href

#print axioms green_correction_deriv45
#print axioms green_correction_split45
#print axioms green_actual_energy_ae45
#print axioms green_actual_energy_integrable45
#print axioms green_actual_gradient_integrable45
#print axioms green_actual_weak45
end BlochFresh
