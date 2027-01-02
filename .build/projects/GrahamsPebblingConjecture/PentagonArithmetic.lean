import Init.Omega
namespace Pebbling.Pentagon

theorem replenishment_budget (p n d q B y v : Nat)
    (order : n ≤ p) (gap : p+2*n ≤ 5*d+4)
    (row : p+d+4 ≤ 4*n) (positive : 1 ≤ q)
    (upper : B+d < p) (ymin : p+d+q ≤ y)
    (gain : p+5*d+2*q+3 ≤ 2*n+2*B+v) :
    n+2*q ≤ v ∧ p+2*q ≤ B+v ∧
      (3*p+4*q ≤ y+v+2*B ∨ 4*p ≤ y+v+2*B ∨ p=3) := by
  have supply : n+2*q ≤ v := by
    by_cases sm : p ≤ 2
    · have h : p=0 ∨ p=1 ∨ p=2 := by omega
      rcases h with h|h|h <;> omega
    omega
  refine ⟨supply,by omega,?_⟩
  by_cases m : 3*p+4*q ≤ y+v+2*B
  · exact Or.inl m
  by_cases k : 4*p ≤ y+v+2*B
  · exact Or.inr (Or.inl k)
  have lower : d ≤ q := by omega
  have upperP : 4*d ≤ p := by omega
  have tiny : p ≤ 6 := by omega
  have choices : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  rcases choices with e|e|e|e|e|e|e <;> omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.replenishment_budget
