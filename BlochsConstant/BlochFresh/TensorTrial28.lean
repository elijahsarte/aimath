module

public import BlochFresh.GreenTrial27

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BlochFresh

/-- The symmetric two-dimensional Green tensor is positive when its first
    diagonal entry is positive and its determinant is nonnegative. -/
theorem tensor_quadratic28 (a b c x y : ℝ) (ha : 0 < a)
    (hd : 0 ≤ a*c-b^2) : 0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  have hh : 0 ≤ (a*x+b*y)^2+(a*c-b^2)*y^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
  have he : a*(a*x^2+2*b*x*y+c*y^2) = (a*x+b*y)^2+(a*c-b^2)*y^2 := by ring
  have hp : 0 ≤ a*(a*x^2+2*b*x*y+c*y^2) := by rw [he]; exact hh
  by_contra! h
  have hn := mul_neg_of_pos_of_neg ha h
  linarith

/-- The actual two-component gradient fields give the trial polynomial
    pointwise, eliminating the abstract nonnegative-polynomial hypothesis. -/
def tensorEnergy28 (a b c x y : ℝ) : ℝ := a*x^2+2*b*x*y+c*y^2

def tensorMixed28 (a b c x y u v : ℝ) : ℝ := a*x*u+b*(x*v+y*u)+c*y*v

theorem tensor_trial_point28 (a b c x y u v s : ℝ) (ha : 0 < a)
    (hd : 0 ≤ a*c-b^2) :
    0 ≤ tensorEnergy28 a b c x y-2*s*tensorMixed28 a b c x y u v+
      s^2*tensorEnergy28 a b c u v := by
  have h := tensor_quadratic28 a b c (x-s*u) (y-s*v) ha hd
  unfold tensorEnergy28 tensorMixed28
  calc
    0 ≤ a*(x-s*u)^2+2*b*(x-s*u)*(y-s*v)+c*(y-s*v)^2 := h
    _ = _ := by ring

/-- Integral variational estimate for an explicitly symmetric coefficient
    tensor and actual gradient components. No ellipticity or positivity of
    the trial polynomial needs to be separately postulated. -/
theorem tensor_trial_integral28 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a b c x y u v : α → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 < a z) (hdet : ∀ᵐ z ∂μ, 0 ≤ a z*c z-(b z)^2)
    (hE : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (x z) (y z)) μ)
    (hM : Integrable (fun z => tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z)) μ)
    (hD : Integrable (fun z => tensorEnergy28 (a z) (b z) (c z) (u z) (v z)) μ)
    (hd : 0 < (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ)) :
    (∫ z, tensorMixed28 (a z) (b z) (c z) (x z) (y z) (u z) (v z) ∂μ)^2 /
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (u z) (v z) ∂μ) ≤
      (∫ z, tensorEnergy28 (a z) (b z) (c z) (x z) (y z) ∂μ) := by
  apply green_trial_integral27 μ _ _ _ hE hM hD hd
  intro s
  filter_upwards [ha,hdet] with z hza hzd
  exact tensor_trial_point28 (a z) (b z) (c z) (x z) (y z) (u z) (v z) s hza hzd

/-- For the Green tensor det(A) A⁻¹ A⁻ᵀ of a nonsingular real affine
    deformation, the two-dimensional numerator has positive diagonal and
    determinant exactly one after division by det(A). -/
theorem green_tensor_entries28 (p q r s : ℝ) (hd : 0 < p*s-q*r) :
    0 < (s^2+q^2)/(p*s-q*r) ∧
      ((s^2+q^2)/(p*s-q*r))*((r^2+p^2)/(p*s-q*r))-
        ((-(s*r+q*p))/(p*s-q*r))^2 = 1 := by
  have hnum : 0 < s^2+q^2 := by
    by_contra! h
    have hs2 : s^2 = 0 := le_antisymm (by linarith [sq_nonneg q]) (sq_nonneg s)
    have hq2 : q^2 = 0 := le_antisymm (by linarith [sq_nonneg s]) (sq_nonneg q)
    have hs : s = 0 := by simpa using hs2
    have hq : q = 0 := by simpa using hq2
    rw [hs,hq] at hd
    linarith
  refine ⟨div_pos hnum hd, ?_⟩
  calc
    _ = ((s^2+q^2)*(r^2+p^2)-(-(s*r+q*p))^2)/(p*s-q*r)^2 := by
      rw [div_pow, div_mul_div_comm, ← pow_two (p*s-q*r), ← sub_div]
    _ = (p*s-q*r)^2/(p*s-q*r)^2 := by
      congr 1
      ring
    _ = 1 := div_self (pow_ne_zero 2 (ne_of_gt hd))

#print axioms tensor_quadratic28
#print axioms tensor_trial_point28
#print axioms tensor_trial_integral28
#print axioms green_tensor_entries28
end BlochFresh
