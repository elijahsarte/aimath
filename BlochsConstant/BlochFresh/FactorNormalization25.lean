module

public import BlochFresh.CentralGreen24

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- The derivative of the factored map is determined by the undeformed
    central neighborhood. The factor's derivative is not independent data. -/
theorem central_factor_derivative25 {F H K : ℂ → ℂ} {a b c : ℂ}
    (hK0 : K 0 = 0) (hK : HasDerivAt K b 0)
    (hH : HasDerivAt H a 0) (hF : HasDerivAt F c 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z) : a*b = c := by
  have hd : HasDerivAt (H ∘ K) (a*b) 0 := by
    have hh : HasDerivAt H a (K 0) := by rw [hK0]; exact hH
    exact hh.comp 0 hK
  have heq : (H ∘ K) =ᶠ[𝓝 (0 : ℂ)] F := he
  have h := hd.congr_of_eventuallyEq heq.symm
  exact h.deriv.symm.trans hF.deriv

/-- The same normalization expressed in terms of positive moduli. -/
theorem central_factor_norm25 {F H K : ℂ → ℂ} {a b c : ℂ}
    (hK0 : K 0 = 0) (hK : HasDerivAt K b 0)
    (hH : HasDerivAt H a 0) (hF : HasDerivAt F c 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z) (hb : b ≠ 0) :
    ‖a‖ = ‖c‖ / ‖b‖ := by
  have hn : ‖a‖ * ‖b‖ = ‖c‖ := by
    rw [← norm_mul, central_factor_derivative25 hK0 hK hH hF he]
  exact (eq_div_iff (ne_of_gt (norm_pos_iff.mpr hb))).2 hn

/-- The three actual primitives vanish near zero, so a factor of the
    combined map agrees there with the original map. -/
theorem primitive_factor_central25 {F H K V W X : ℂ → ℂ} {t : ℝ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = primitiveDeform23 F V W X t z)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), V z = 0 ∧ W z = 0 ∧ X z = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z := by
  filter_upwards [hf,hz] with z h1 h2
  exact h1.trans (primitive_deform_central23 h2.1 h2.2.1 h2.2.2)

/-- The central Green logarithm is tied to the derivative of K, not an
    independent normalization parameter. -/
theorem central_factor_log25 {F H K : ℂ → ℂ} {a b c : ℂ}
    (hK0 : K 0 = 0) (hK : HasDerivAt K b 0)
    (hH : HasDerivAt H a 0) (hF : HasDerivAt F c 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), H (K z) = F z) (hb : b ≠ 0) (hc : c ≠ 0) :
    Real.log (‖a‖ / ‖c‖) = -Real.log ‖b‖ := by
  have hbn : ‖b‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hb)
  have hcn : ‖c‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hc)
  have hr : ‖a‖ / ‖c‖ = 1 / ‖b‖ := by
    rw [central_factor_norm25 hK0 hK hH hF he hb]
    field_simp [hbn,hcn]
  rw [hr, Real.log_div one_ne_zero hbn, Real.log_one, zero_sub]

#print axioms central_factor_log25
#print axioms central_factor_derivative25
#print axioms central_factor_norm25
#print axioms primitive_factor_central25
end BlochFresh
