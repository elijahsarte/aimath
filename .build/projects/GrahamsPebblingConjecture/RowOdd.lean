import RowOptimum

namespace Pebbling.Row
open Finset SimpleGraph

theorem arm_bound (A X : ℕ) :
    (A+1)/2+(X+1)/2 ≤ 2*arm A X+2 := by
  unfold arm
  omega

theorem arm_tight (A X : ℕ)
    (tight : (A+1)/2+(X+1)/2 = 2*arm A X+2) :
    A ≤ 1 ∧ X%2=1 ∧ A+X/2 = 2*arm A X+1 := by
  unfold arm at *
  omega

private theorem improve (A X Y B : ℕ)
    (la : A+X/2 = 2*arm A X+1) (lb : B+Y/2 = 2*arm B Y+1)
    (hy : Y%2=1) (big : 2 ≤ X) :
    arm A X + arm B Y < optimum A X Y B := by
  have l : arm A (X-2) = arm A X := by unfold arm at *; omega
  have h : arm B (Y+1) = arm B Y + 1 := by unfold arm at *; omega
  apply lt_of_lt_of_le _ ((le_max_left _ _).trans (le_max_right _ _))
  rw [across,ite_eq_left big,l,h]
  omega

theorem odd_budget (T A X Y B : ℕ) :
    (T+1)/2+(A+1)/2+(X+1)/2+(Y+1)/2+(B+1)/2 ≤
      max 4 (2*(T+optimum A X Y B)+3) := by
  have l := arm_bound A X
  have h := arm_bound B Y
  have le : arm A X + arm B Y ≤ optimum A X Y B := le_max_left _ _
  by_contra! bad
  obtain ⟨a,hx,la⟩ := arm_tight A X (by omega)
  obtain ⟨b,hy,lb⟩ := arm_tight B Y (by omega)
  by_cases x : 2 ≤ X
  · have := improve A X Y B la lb hy x
    omega
  by_cases y : 2 ≤ Y
  · have inc := improve B Y X A lb la hx y
    rw [optimum_symm] at inc
    omega
  omega

end Pebbling.Row
#print axioms Pebbling.Row.odd_budget
