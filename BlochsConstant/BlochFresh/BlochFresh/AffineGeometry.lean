module

public import BlochFresh.Core
public import BlochFresh.StructuralUpper

@[expose] public section
noncomputable section
namespace BlochFresh

/-- Each torus may be changed independently. Both maps agree along the slit. -/
def affineDeform (s l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1+s*p.2,l*p.2)

theorem slit_agreement (s₁ l₁ s₂ l₂ x : ℝ) :
    affineDeform s₁ l₁ (x,0) = affineDeform s₂ l₂ (x,0) := by simp [affineDeform]

theorem affine_injective (s l : ℝ) (hl : l ≠ 0) : Function.Injective (affineDeform s l) := by
  intro p q h
  have hy : l*p.2 = l*q.2 := congrArg Prod.snd h
  have hx : p.1+s*p.2 = q.1+s*q.2 := congrArg Prod.fst h
  have hy' : p.2 = q.2 := mul_left_cancel₀ hl hy
  have hx' : p.1 = q.1 := by rw [hy'] at hx; linarith
  exact Prod.ext hx' hy'

/-- Pullback conductivity det(A) A⁻¹ A⁻ᵀ, as a quadratic form.
    Valid for finite shear and positive dilation, not merely infinitesimal shear. -/
def affineEnergy (s l u v : ℝ) : ℝ := l*u^2+(s*u-v)^2/l

theorem affineEnergy_nonneg (s l u v : ℝ) (hl : 0 < l) : 0 ≤ affineEnergy s l u v := by
  unfold affineEnergy
  positivity

theorem affineEnergy_pos (s l u v : ℝ) (hl : 0 < l) (hv : u ≠ 0 ∨ v ≠ 0) :
    0 < affineEnergy s l u v := by
  unfold affineEnergy
  rcases hv with hu | hv
  · exact add_pos_of_pos_of_nonneg (mul_pos hl (sq_pos_of_ne_zero hu)) (div_nonneg (sq_nonneg _) (le_of_lt hl))
  · by_cases hu : u = 0
    · simpa [hu] using div_pos (sq_pos_of_ne_zero hv) hl
    · exact add_pos_of_pos_of_nonneg (mul_pos hl (sq_pos_of_ne_zero hu)) (div_nonneg (sq_nonneg _) (le_of_lt hl))

/-- Actual circumcenter of a unit-base triangle with apex (1/2+x,y). -/
def centerY (x y : ℝ) : ℝ := (x^2+y^2-1/4)/(2*y)

def faceRadiusSq (x y : ℝ) : ℝ := 1/4 + centerY x y ^ 2

theorem apex_equidistant (x y : ℝ) (hy : y ≠ 0) :
    x^2+(y-centerY x y)^2 = faceRadiusSq x y := by
  unfold faceRadiusSq centerY
  field_simp [hy]
  ring

theorem faceRadius_formula (x y : ℝ) (hy : y ≠ 0) :
    faceRadiusSq x y = ((1/4+x^2+y^2)^2-x^2)/(4*y^2) := by
  unfold faceRadiusSq centerY
  field_simp [hy]
  ring

theorem faceRadius_floor (x y : ℝ) : 1/4 ≤ faceRadiusSq x y := by
  unfold faceRadiusSq
  linarith [sq_nonneg (centerY x y)]

/-- Optimize over both faces and the choice of normalization point. A candidate
    supplies a verified normalized map and global radius estimate, not merely
    a local face calculation. N is a certified positive normalization factor. -/
theorem two_face_witness {f : ℂ → ℂ} {x₁ y₁ x₂ y₂ N U : ℝ}
    (hf : Normalized f) (hn : 0 < N) (hu : 0 ≤ U)
    (hcap : RadiusCap f (max (Real.sqrt (faceRadiusSq x₁ y₁))
      (Real.sqrt (faceRadiusSq x₂ y₂))/N))
    (h₁ : faceRadiusSq x₁ y₁ ≤ (U*N)^2)
    (h₂ : faceRadiusSq x₂ y₂ ≤ (U*N)^2) : UpperWitness U := by
  have hs : 0 ≤ U*N := mul_nonneg hu (le_of_lt hn)
  have hface : ∀ x y : ℝ, faceRadiusSq x y ≤ (U*N)^2 →
      Real.sqrt (faceRadiusSq x y) ≤ U*N := by
    intro x y h
    calc
      Real.sqrt (faceRadiusSq x y) ≤ Real.sqrt ((U*N)^2) := Real.sqrt_le_sqrt h
      _ = U*N := Real.sqrt_sq hs
  refine ⟨f,hf,?_⟩
  intro r hr
  apply le_trans (hcap r hr)
  apply (div_le_iff₀ hn).mpr
  exact max_le (hface _ _ h₁) (hface _ _ h₂)

#print axioms slit_agreement
#print axioms affineEnergy_pos
#print axioms apex_equidistant
#print axioms faceRadius_formula
#print axioms two_face_witness
end BlochFresh
