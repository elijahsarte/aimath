module

public import BlochFresh.GreenWeakTransport42

@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- The actual real scalar derivative is recovered from its two Cartesian
    components. No complex differentiability of the scalar is required. -/
theorem scalar_cartesian43 (P : ℂ →L[ℝ] ℝ) (z : ℂ) :
    P z = z.re * P 1 + z.im * P Complex.I := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  calc
    P z = P (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg P hz.symm
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- Cartesian derivatives of a genuine scalar composition are the
    transpose pullback, provided the two real derivatives exist. -/
theorem green_gradient_chain43 {K : ℂ → ℂ} {ψ : ℂ → ℝ} {z : ℂ}
    (D : ℂ →L[ℝ] ℂ) (P : ℂ →L[ℝ] ℝ)
    (hD : HasFDerivAt K D z) (hP : HasFDerivAt ψ P (K z)) :
    fderiv ℝ (fun w => ψ (K w)) z 1 =
      pullX42 K (fun w => fderiv ℝ ψ w 1) (fun w => fderiv ℝ ψ w Complex.I) z ∧
    fderiv ℝ (fun w => ψ (K w)) z Complex.I =
      pullY42 K (fun w => fderiv ℝ ψ w 1) (fun w => fderiv ℝ ψ w Complex.I) z := by
  have hc : HasFDerivAt (fun w => ψ (K w)) (P.comp D) z := hP.comp z hD
  unfold pullX42 pullY42
  rw [hc.fderiv, hD.fderiv]
  change P (D 1) = (D 1).re * (fderiv ℝ ψ (K z)) 1 +
      (D 1).im * (fderiv ℝ ψ (K z)) Complex.I ∧
    P (D Complex.I) = (D Complex.I).re * (fderiv ℝ ψ (K z)) 1 +
      (D Complex.I).im * (fderiv ℝ ψ (K z)) Complex.I
  rw [hP.fderiv]
  exact ⟨scalar_cartesian43 P (D 1), scalar_cartesian43 P (D Complex.I)⟩

/-- For the same factor chart, pointwise differentiability of a scalar at
    almost all chart images suffices for the actual a.e. gradient chain. -/
theorem factor_gradient_chain43 {G H K : ℂ → ℂ} (h : FactorDerivativeData32 G H K)
    (ψ : ℂ → ℝ)
    (hψ : ∀ᵐ z ∂(volume.restrict unitDisk), ∃ P : ℂ →L[ℝ] ℝ, HasFDerivAt ψ P (K z)) :
    ∀ᵐ z ∂(volume.restrict unitDisk),
      fderiv ℝ (fun w => ψ (K w)) z 1 =
        pullX42 K (fun w => fderiv ℝ ψ w 1) (fun w => fderiv ℝ ψ w Complex.I) z ∧
      fderiv ℝ (fun w => ψ (K w)) z Complex.I =
        pullY42 K (fun w => fderiv ℝ ψ w 1) (fun w => fderiv ℝ ψ w Complex.I) z := by
  filter_upwards [h,hψ] with z hz hp
  obtain ⟨D,_,hD,_,_,_,_,_⟩ := hz
  obtain ⟨P,hP⟩ := hp
  exact green_gradient_chain43 D P hD hP

/-- The gradient of the sum of reference and correction is the actual
    transported scalar gradient, when their scalar identity holds locally.
    This does not assume the gradient chain identity as a premise. -/
theorem green_correction_chain43 {K : ℂ → ℂ} {ψ R U : ℂ → ℝ} {z : ℂ}
    (D : ℂ →L[ℝ] ℂ) (P A B : ℂ →L[ℝ] ℝ)
    (hD : HasFDerivAt K D z) (hP : HasFDerivAt ψ P (K z))
    (hR : HasFDerivAt R A z) (hU : HasFDerivAt U B z)
    (he : (fun w => R w + U w) =ᶠ[𝓝 z] (fun w => ψ (K w))) :
    A 1+B 1 = pullX42 K (fun w => fderiv ℝ ψ w 1) (fun w => fderiv ℝ ψ w Complex.I) z ∧
    A Complex.I+B Complex.I = pullY42 K (fun w => fderiv ℝ ψ w 1) (fun w => fderiv ℝ ψ w Complex.I) z := by
  have hs : HasFDerivAt (fun w => R w + U w) (A+B) z := hR.add hU
  have hc : HasFDerivAt (fun w => ψ (K w)) (A+B) z := hs.congr_of_eventuallyEq he.symm
  have hchain := green_gradient_chain43 D P hD hP
  rw [hc.fderiv] at hchain
  exact hchain

#print axioms scalar_cartesian43
#print axioms green_gradient_chain43
#print axioms factor_gradient_chain43
#print axioms green_correction_chain43
end BlochFresh
