module

public import BlochFresh.DistortionGreen22

@[expose] public section
noncomputable section
namespace BlochFresh

/-- The signed primitive cancels the central lift, while the compact-cylinder
    and all-face contributions produce the signs on every other face. -/
def signedPrimitive23 (C A U : ℂ → ℂ) (z : ℂ) : ℂ :=
  2*C z-A z-U z

theorem signed_primitive_continuous23 {C A U : ℂ → ℂ}
    (hC : ContinuousOn C unitDisk) (hA : ContinuousOn A unitDisk)
    (hU : ContinuousOn U unitDisk) : ContinuousOn (signedPrimitive23 C A U) unitDisk := by
  unfold signedPrimitive23
  exact ((continuousOn_const.mul hC).sub hA).sub hU

theorem signed_primitive_central23 {C A U : ℂ → ℂ} {z : ℂ}
    (hC : C z = A z) (hU : U z = A z) : signedPrimitive23 C A U z = 0 := by
  unfold signedPrimitive23
  rw [hC, hU]
  ring

/-- Rotated primitives can be summed on the disk; the same sum is used
    for the central cancellation and the affine face calculation. -/
def primitiveDeform23 (F V W X : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  F z+(t : ℂ)*(V z+W z+X z)

theorem primitive_deform_continuous23 {F V W X : ℂ → ℂ} {t : ℝ}
    (hF : ContinuousOn F unitDisk) (hV : ContinuousOn V unitDisk)
    (hW : ContinuousOn W unitDisk) (hX : ContinuousOn X unitDisk) :
    ContinuousOn (primitiveDeform23 F V W X t) unitDisk := by
  unfold primitiveDeform23
  exact hF.add (continuousOn_const.mul ((hV.add hW).add hX))

theorem primitive_deform_central23 {F V W X : ℂ → ℂ} {t : ℝ} {z : ℂ}
    (hV : V z = 0) (hW : W z = 0) (hX : X z = 0) :
    primitiveDeform23 F V W X t z = F z := by
  simp [primitiveDeform23, hV, hW, hX]

/-- The affine data of all three primitives yield the affine data of
    the actual combined map, without independent face translations. -/
theorem primitive_deform_face23 {F V W X : ℂ → ℂ} {t : ℝ} {z : ℂ}
    (S T M : ℂ →ₗ[ℝ] ℂ) (a b c : ℂ)
    (hV : V z = S (F z)+a) (hW : W z = T (F z)+b)
    (hX : X z = M (F z)+c) :
    primitiveDeform23 F V W X t z =
      F z+(t : ℂ)*(S (F z)+T (F z)+M (F z))+(t : ℂ)*(a+b+c) := by
  unfold primitiveDeform23
  rw [hV, hW, hX]
  ring

#print axioms signed_primitive_continuous23
#print axioms signed_primitive_central23
#print axioms primitive_deform_continuous23
#print axioms primitive_deform_central23
#print axioms primitive_deform_face23
end BlochFresh
