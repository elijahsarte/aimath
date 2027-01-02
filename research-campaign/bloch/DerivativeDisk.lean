import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/- OpenAI Codex. Exact support bound for the shifted derivative disk. -/
namespace BlochResearch
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem quadratic_cap (a b c l m x y : K) (ha : 0 < a)
    (hd : 0 < a*c-b^2) :
    l*x+m*y-a*x^2-2*b*x*y-c*y^2 ≤
      (c*l^2+a*m^2-2*b*l*m)/(4*(a*c-b^2)) := by
  let D := a*c-b^2
  apply (le_div_iff₀ (mul_pos (by exact_mod_cast (by decide : (0:ℕ)<4)) hd)).mpr
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ ha
  have h := add_nonneg (mul_nonneg hd.le (sq_nonneg (2*a*x+2*b*y-l)))
    (sq_nonneg (2*D*y+b*l-a*m))
  convert h using 1
  dsimp [D]
  ring

theorem derivative_disk_cap (A P a J L C x y : K)
    (ha : 0 < A-P) (hd : 0 < A^2-P^2-a^2*J^2) :
    C+L*x+(1+a^2)*J*y-(A-P)*x^2-2*a*J*x*y-(A+P)*y^2 ≤
    C+((A+P)*L^2+J^2*(1+a^2)*((A-P)*(1+a^2)-2*a*L))/(4*(A^2-P^2-a^2*J^2)) := by
  have eq : (A-P)*(A+P)-(a*J)^2 = A^2-P^2-a^2*J^2 := by ring
  have h := quadratic_cap (A-P) (a*J) (A+P) L ((1+a^2)*J) x y ha (by rwa [eq])
  rw [eq] at h
  convert add_le_add_right h C using 1 <;> ring

#print axioms quadratic_cap
#print axioms derivative_disk_cap
end BlochResearch
