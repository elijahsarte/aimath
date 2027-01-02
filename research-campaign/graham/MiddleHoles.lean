import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Distinct accounts for near and middle vacancies. -/
namespace Pebbling.MiddleHoles

theorem count (T W A B N Z D P R Q : ℕ)
    (mass : W=2*A+2*B+4+T) (selected : W ≤ 2*A+2*N)
    (savings : D+2*Z ≤ T) (reserved : P ≤ Z) (removed : R ≤ B)
    (anchor : N ≤ P+R+Q+1) : D<2*Q := by omega

theorem price (h E H p q : ℕ)
    (many : 2 ≤ E) (vacant : 1 ≤ H) (holes : 9+E+H ≤ h)
    (left : p ≤ 3) (right : q ≤ 3) : p+q+2+6 ≤ h+2 := by omega

theorem orientation {V : Type*} (x y z : V) (different : x ≠ z) :
    y ≠ x ∨ y ≠ z := by
  by_cases h : y=x
  · exact Or.inr fun e => different (h.symm.trans e)
  exact Or.inl h

#print axioms count
#print axioms price
#print axioms orientation
end Pebbling.MiddleHoles
