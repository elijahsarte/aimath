module

public import Mathlib

@[expose] public section
namespace BlochStructural

/-- A positive semidefinite energy applied to v - s*w gives a lower bound
on the energy of v. R is the bilinear residual and D is the test energy. -/
theorem residual_energy (E R D : ℝ) (hD : 0 < D)
    (h : ∀ s : ℝ, 0 ≤ E - 2*s*R + s^2*D) : R^2 / D ≤ E := by
  have hs := h (R/D)
  have hid : E - 2*(R/D)*R + (R/D)^2*D = E - R^2/D := by
    field_simp [ne_of_gt hD]
    ring
  rw [hid] at hs
  linarith

/-- In Zhang's Green comparison, keeping a certified residual lowers the log cap. -/
theorem corrected_cap (L I G E R D : ℝ) (hD : 0 < D)
    (hcap : L ≤ I + G - E)
    (henergy : ∀ s : ℝ, 0 ≤ E - 2*s*R + s^2*D) :
    L ≤ I + G - R^2/D := by
  have h := residual_energy E R D hD henergy
  linarith

/-- The numerator of the squared circumradius of a general triangle
(0,0), (1,0), (1/2+x,y). The denominator is 4*y^2. -/
theorem circumradius_numerator (x y : ℝ) :
    ((1/2+x)^2+y^2)*((1/2-x)^2+y^2) =
      (1/4+x^2+y^2)^2-x^2 := by ring

/-- The classical equilateral value and finite shears are special cases. -/
theorem equilateral_shear (t h : ℝ) (hh : h^2 = 3/4) :
    ((1/2+t*h)^2+h^2)*((1/2-t*h)^2+h^2) =
      1+3/4*t^2+9/16*t^4 := by
  rw [circumradius_numerator]
  have ht : (t*h)^2 = t^2*(3/4) := by rw [mul_pow, hh]
  rw [ht, hh]
  ring

#print axioms residual_energy
#print axioms corrected_cap
#print axioms circumradius_numerator
#print axioms equilateral_shear
end BlochStructural
