import Std
namespace Pebbling

/-- The three activation phases and the terminal pure pile. -/
theorem cross_phases (u x b e d l h z k : Nat)
    (size : e+d+2*l+h ≤ b)
    (double : 2*(e+d) ≤ x)
    (indep : 2*(d+h) ≤ x)
    (room : e+2*d+2*l+h+2 ≤ x+b)
    (phase :
      z ≤ 2*k+1 ∨
      z+2*e ≤ 4*k+3 ∨
      (∃ q, k = e+u+d+l+q ∧ z ≤ 2*e+4*(u+d+l)+6*q+5) ∨
      (∃ r, k = e+u+d+l+h+r ∧ z ≤ 2*e+4*(u+d+l)+6*h+8*r+7)) :
    z+u+3*e+2*d+2*l+h ≤ max (1+u+x+b+4*k) (7+8*k) := by
  rcases phase with h1 | h2 | ⟨q,h3,h4⟩ | ⟨r,h5,h6⟩ <;> omega

theorem cross_room (x b e d l h : Nat)
    (two : 2 ≤ b)
    (size : e+d+2*l+h ≤ b)
    (double : 2*(e+d) ≤ x)
    (active : 0 < e+d+l+h → 2 ≤ x)
    (isolated : d = 1 → e = 0 → 0 < l+h → 4 ≤ x) :
    e+2*d+2*l+h+2 ≤ x+b := by omega

theorem cross_phase_choice (u e d l h z : Nat) :
    let i := min e (z/2)
    let j := min (u+d+l) ((z-2*i)/4)
    let q := min h ((z-2*i-4*j)/6)
    let r := (z-2*i-4*j-6*q)/8
    let k := i+j+q+r
    2*i+4*j+6*q+8*r ≤ z ∧
      (z ≤ 2*k+1 ∨ z+2*e ≤ 4*k+3 ∨
      (k = e+u+d+l+q ∧ z ≤ 2*e+4*(u+d+l)+6*q+5) ∨
      (k = e+u+d+l+h+r ∧ z ≤ 2*e+4*(u+d+l)+6*h+8*r+7)) := by
  dsimp only
  omega

end Pebbling
#print axioms Pebbling.cross_phases
#print axioms Pebbling.cross_room
#print axioms Pebbling.cross_phase_choice
