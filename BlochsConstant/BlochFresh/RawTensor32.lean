module

public import BlochFresh.FactorExistence31

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Local Lipschitz bounds glue under addition using one common source ball. -/
theorem local_lip_add32 {U V : ℂ → ℂ} (hU : LocallyLipschitzDisk31 U)
    (hV : LocallyLipschitzDisk31 V) : LocallyLipschitzDisk31 (fun z => U z+V z) := by
  intro z hz
  obtain ⟨a,A,ha,hA,hball,hsec⟩ := hU z hz
  obtain ⟨b,B,hb,hB,hball',hsec'⟩ := hV z hz
  have hsa : Metric.ball z (min a b) ⊆ Metric.ball z a := Metric.ball_subset_ball (min_le_left _ _)
  have hsb : Metric.ball z (min a b) ⊆ Metric.ball z b := Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨min a b,A+B,lt_min ha hb,add_nonneg hA hB,hsa.trans hball,?_⟩
  intro x hx y hy
  have h1 := hsec x (hsa hx) y (hsa hy)
  have h2 := hsec' x (hsb hx) y (hsb hy)
  have he : U x+V x-(U y+V y) = (U x-U y)+(V x-V y) := by ring
  rw [he]
  exact le_trans (norm_add_le _ _) (by rw [add_mul]; exact add_le_add h1 h2)

/-- Complex scalar multiplication preserves local Lipschitz regularity. -/
theorem local_lip_scale32 {U : ℂ → ℂ} (hU : LocallyLipschitzDisk31 U) (c : ℂ) :
    LocallyLipschitzDisk31 (fun z => c*U z) := by
  intro z hz
  obtain ⟨a,A,ha,hA,hball,hsec⟩ := hU z hz
  refine ⟨a,‖c‖*A,ha,mul_nonneg (norm_nonneg _) hA,hball,?_⟩
  intro x hx y hy
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsec x hx y hy) (norm_nonneg _)

/-- The combined raw map inherits local source regularity from the
    original developing map and the three globally defined primitives. -/
theorem primitive_local_lip32 {F V W X : ℂ → ℂ} (t : ℝ)
    (hF : LocallyLipschitzDisk31 F) (hV : LocallyLipschitzDisk31 V)
    (hW : LocallyLipschitzDisk31 W) (hX : LocallyLipschitzDisk31 X) :
    LocallyLipschitzDisk31 (primitiveDeform23 F V W X t) :=
  local_lip_add32 hF (local_lip_scale32 (local_lip_add32 (local_lip_add32 hV hW) hX) (t : ℂ))

/-- The signed primitive's three terms are locally Lipschitz whenever
    the constituent closed-form primitives are locally Lipschitz. -/
theorem signed_local_lip32 {C A U : ℂ → ℂ}
    (hC : LocallyLipschitzDisk31 C) (hA : LocallyLipschitzDisk31 A)
    (hU : LocallyLipschitzDisk31 U) : LocallyLipschitzDisk31 (signedPrimitive23 C A U) := by
  have h := local_lip_add32 (local_lip_add32 (local_lip_scale32 hC (2 : ℂ))
    (local_lip_scale32 hA (-1 : ℂ))) (local_lip_scale32 hU (-1 : ℂ))
  have he : (fun z : ℂ => (2 : ℂ)*C z+(-1 : ℂ)*A z+(-1 : ℂ)*U z) =
      signedPrimitive23 C A U := by
    funext z
    unfold signedPrimitive23
    ring
  rw [← he]
  exact h

/-- A conformal factor acts on a real derivative by left multiplication
    by a similarity. The determinant scales by its squared modulus. -/
theorem similarity_det32 (p q r s a b : ℝ) :
    (a*p-b*r)*(a*s+b*q)-(a*q-b*s)*(a*r+b*p) = (a^2+b^2)*(p*s-q*r) := by ring

/-- Invariance of the Green tensor under postcomposition by a nonzero
    complex similarity. The three independent entries agree exactly. -/
theorem green_similarity32 (p q r s a b : ℝ) (hd : 0 < p*s-q*r)
    (hm : 0 < a^2+b^2) :
    let P := a*p-b*r
    let Q := a*q-b*s
    let R := a*r+b*p
    let S := a*s+b*q
    (S^2+Q^2)/(P*S-Q*R) = (s^2+q^2)/(p*s-q*r) ∧
    (-(S*R+Q*P))/(P*S-Q*R) = (-(s*r+q*p))/(p*s-q*r) ∧
    (R^2+P^2)/(P*S-Q*R) = (r^2+p^2)/(p*s-q*r) := by
  dsimp
  have hp := mul_pos hm hd
  rw [similarity_det32]
  refine ⟨?_,?_,?_⟩
  · apply (div_eq_div_iff (ne_of_gt hp) (ne_of_gt hd)).2
    ring
  · apply (div_eq_div_iff (ne_of_gt hp) (ne_of_gt hd)).2
    ring
  · apply (div_eq_div_iff (ne_of_gt hp) (ne_of_gt hd)).2
    ring

/-- A real derivative is recorded in the fixed Cartesian source frame. -/
def greenEntries32 (D : ℂ →L[ℝ] ℂ) : ℝ × ℝ × ℝ :=
  let p := (D 1).re
  let q := (D Complex.I).re
  let r := (D 1).im
  let s := (D Complex.I).im
  ((s^2+q^2)/(p*s-q*r), (-(s*r+q*p))/(p*s-q*r), (r^2+p^2)/(p*s-q*r))

def realJacobian32 (D : ℂ →L[ℝ] ℂ) : ℝ :=
  (D 1).re*(D Complex.I).im-(D Complex.I).re*(D 1).im

/-- The same tensor is obtained from the real derivatives of K and H∘K
    at a regular point of the factorization. This is the missing algebraic
    identification, not a weak Green equation or a global cap. -/
theorem green_chain32 (D E : ℂ →L[ℝ] ℂ) (c : ℂ)
    (hd : 0 < realJacobian32 D) (hc : 0 < c.re^2+c.im^2)
    (h1 : E 1 = c*D 1) (hi : E Complex.I = c*D Complex.I) :
    greenEntries32 E = greenEntries32 D := by
  unfold realJacobian32 at hd
  obtain ⟨hA,hB,hC⟩ := green_similarity32 (D 1).re (D Complex.I).re
    (D 1).im (D Complex.I).im c.re c.im hd hc
  unfold greenEntries32
  rw [h1,hi]
  simp only [Complex.mul_re,Complex.mul_im]
  exact congrArg₂ Prod.mk hA (congrArg₂ Prod.mk hB hC)

#print axioms local_lip_add32
#print axioms local_lip_scale32
#print axioms primitive_local_lip32
#print axioms signed_local_lip32
#print axioms similarity_det32
#print axioms green_similarity32
#print axioms green_chain32
end BlochFresh
