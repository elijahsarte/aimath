module

public import BlochFresh.SharpGreen34

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- Exact determinant-one identity for the forcing covector (T-I)r in
    the inverse tensor metric. -/
theorem green_inverse_forcing35 (a b c r s : ℝ) (hd : a*c-b^2 = 1) :
    tensorEnergy28 c (-b) a ((a-1)*r+b*s) (b*r+(c-1)*s) =
      (a+c-2)*(r^2+s^2) := by
  calc
    _ = (a+c-2)*(r^2+s^2)+(a*c-b^2-1)*
        (tensorEnergy28 a b c r s-2*(r^2+s^2)) := by
      unfold tensorEnergy28
      ring
    _ = _ := by rw [hd]; ring

/-- Completion of the square in the actual tensor metric. The reference
    gradient need only be square integrable on the deformation support. -/
theorem green_forcing_completion35 (a b c r s u v : ℝ) (ha : 0 < a)
    (hd : a*c-b^2 = 1) :
    0 ≤ tensorEnergy28 a b c u v + 2*tensorForcing30 a b c r s u v +
      (a+c-2)*(r^2+s^2) := by
  let p := (a-1)*r+b*s
  let q := b*r+(c-1)*s
  have hn : 0 ≤ a*c-b^2 := by rw [hd]; norm_num
  have hp := tensor_quadratic28 a b c (u+c*p-b*q) (v-b*p+a*q) ha hn
  have he : tensorEnergy28 a b c (u+c*p-b*q) (v-b*p+a*q) =
      tensorEnergy28 a b c u v+2*(a*c-b^2)*tensorForcing30 a b c r s u v+
      (a*c-b^2)*tensorEnergy28 c (-b) a p q := by
    dsimp [p,q,tensorEnergy28,tensorForcing30,tensorMixed28]
    ring
  rw [hd, mul_one, one_mul] at he
  have hi := green_inverse_forcing35 a b c r s hd
  change tensorEnergy28 c (-b) a p q = (a+c-2)*(r^2+s^2) at hi
  rw [hi] at he
  change 0 ≤ tensorEnergy28 a b c (u+c*p-b*q) (v-b*p+a*q) at hp
  rw [he] at hp
  exact hp

/-- The self-test of the weak correction equation bounds its energy by
    the exact inverse-metric forcing norm; no trial gradient is needed. -/
theorem green_self_energy35 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c r s u v : α → ℝ) {M : ℝ}
    (ha : ∀ᵐ z ∂μ, 0 < a z)
    (hd : ∀ᵐ z ∂μ, a z*c z-(b z)^2 = 1)
    (ht : ∀ᵐ z ∂μ, a z+c z-2 ≤ M)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hF : Integrable (fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)) μ)
    (hN : Integrable (fun z => (r z)^2+(s z)^2) μ)
    (hw : (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) =
      -(∫ z, tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z) ∂μ)) :
    (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      M*(∫ z, (r z)^2+(s z)^2 ∂μ) := by
  let E := fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)
  let F := fun z => tensorForcing30 (a z) (b z) (c z) (r z) (s z) (u z) (v z)
  let N := fun z => (r z)^2+(s z)^2
  have hE' : Integrable E μ := hE
  have hF' : Integrable (fun z => (2 : ℝ)*F z) μ := hF.const_mul 2
  have hN' : Integrable (fun z => M*N z) μ := hN.const_mul M
  have hp : ∀ᵐ z ∂μ, 0 ≤ E z+2*F z+M*N z := by
    filter_upwards [ha,hd,ht] with z hza hzd hzt
    have h := green_forcing_completion35 (a z) (b z) (c z) (r z) (s z) (u z) (v z) hza hzd
    have hh := mul_le_mul_of_nonneg_right hzt (show 0 ≤ N z by dsimp [N]; positivity)
    change 0 ≤ E z+2*F z+(a z+c z-2)*N z at h
    linarith
  have h := integral_nonneg_of_ae hp
  have hadd : (∫ z, E z+2*F z+M*N z ∂μ) =
      (∫ z, E z+2*F z ∂μ) + (∫ z, M*N z ∂μ) :=
    integral_add (hE'.add hF') hN'
  have hsum : (∫ z, E z+2*F z ∂μ) =
      (∫ z, E z ∂μ) + (∫ z, 2*F z ∂μ) :=
    integral_add hE' hF'
  have hf : (∫ z, 2*F z ∂μ) = 2*(∫ z, F z ∂μ) := by
    rw [integral_const_mul]
  have hn : (∫ z, M*N z ∂μ) = M*(∫ z, N z ∂μ) := by
    rw [integral_const_mul]
  rw [hadd, hsum, hf, hn] at h
  change (∫ z, E z ∂μ) = -(∫ z, F z ∂μ) at hw
  change (∫ z, E z ∂μ) ≤ M*(∫ z, N z ∂μ)
  linarith

/-- Sharp trace excess from the uniform Beltrami coefficient. -/
theorem green_trace_excess35 (a c k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (ht : a+c ≤ 2*(1+k^2)/(1-k^2)) : a+c-2 ≤ 4*k^2/(1-k^2) := by
  have hp : 0 < 1-k^2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith)]
  apply (le_div_iff₀ hp).2
  have h := (le_div_iff₀ hp).1 ht
  calc
    (a+c-2)*(1-k^2) = (a+c)*(1-k^2)-2*(1-k^2) := by ring
    _ ≤ 2*(1+k^2)-2*(1-k^2) := sub_le_sub_right h _
    _ = 4*k^2 := by ring

/-- Apply the quadratic forcing bound to the actual derivative tensor.
    Integrability and the weak self-test are still hypotheses. -/
theorem factor_green_self_energy35 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1)
    (r s u v : ℂ → ℝ)
    (hE : Integrable (fun z => tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z)) (volume.restrict unitDisk))
    (hF : Integrable (fun z => tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (r z) (s z) (u z) (v z)) (volume.restrict unitDisk))
    (hN : Integrable (fun z => (r z)^2+(s z)^2) (volume.restrict unitDisk))
    (hw : (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z) ∂(volume.restrict unitDisk)) =
      -(∫ z, tensorForcing30 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (r z) (s z) (u z) (v z) ∂(volume.restrict unitDisk))) :
    (∫ z, tensorEnergy28 (greenEntries32 (fderiv ℝ G z)).1
      (greenEntries32 (fderiv ℝ G z)).2.1 (greenEntries32 (fderiv ℝ G z)).2.2 (u z) (v z) ∂(volume.restrict unitDisk)) ≤
      (4*k^2/(1-k^2))*(∫ z, (r z)^2+(s z)^2 ∂(volume.restrict unitDisk)) := by
  let a := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).1
  let b := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.1
  let c := fun z : ℂ => (greenEntries32 (fderiv ℝ G z)).2.2
  have ha : ∀ᵐ z ∂(volume.restrict unitDisk), 0 < a z := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.1
  have hd : ∀ᵐ z ∂(volume.restrict unitDisk), a z*c z-(b z)^2 = 1 := by
    filter_upwards [factor_green_positive33 h] with z hz
    exact hz.2
  have ht : ∀ᵐ z ∂(volume.restrict unitDisk), a z+c z-2 ≤ 4*k^2/(1-k^2) := by
    filter_upwards [factor_green_trace33 h hb hk hk1] with z hz
    exact green_trace_excess35 (a z) (c z) k hk hk1 hz
  exact green_self_energy35 (volume.restrict unitDisk) a b c r s u v ha hd ht hE hF hN hw

#print axioms green_inverse_forcing35
#print axioms green_forcing_completion35
#print axioms green_self_energy35
#print axioms green_trace_excess35
#print axioms factor_green_self_energy35
end BlochFresh
