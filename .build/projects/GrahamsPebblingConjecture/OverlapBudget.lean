import Init.Omega
namespace Pebbling.Pentagon

theorem overlap_budget (p n d q A B a b x y u v T F : Nat)
    (order : n ≤ p) (gap : 9*p ≤ 17*d+10)
    (eq : x+q = p+1) (qa : d+q ≤ a) (near : a ≤ A)
    (cap : x+u+y+2*A ≤ 4*p) (far : 2*p+d < x+y)
    (arm : x+y+B ≤ 3*p)
    (gain : 2*d+3*A+x+2 ≤ 2*n+2*B+v)
    (mass : 5*p+d ≤ x+u+y+v+A+B+T)
    (row : 5*p+d+3*T+4+a ≤ 4*p+3*n+b+A)
    (gateway : y+b ≤ 2*p)
    (ceiling : x+a+F ≤ 2*p)
    (charge : 2*v+2*a+x+2*T+2 ≤ 3*n+u+2*F+2*p) :
    p-B+2*q ≤ v ∧ p+2*(p-B)+4*q ≤ y+v := by
  have small : B+d < p := by omega
  have extra : 6*d+4 ≥ 3*p := by omega
  have cheap : p+5*d+2*q+3 ≤ 2*n+2*B+v := by omega
  refine ⟨by omega,?_⟩
  by_cases h : p+2*(p-B)+4*q ≤ y+v
  · exact h
  have low : 6*d+4 ≤ 3*p+q := by omega
  have tv : p+d+A ≤ T+v+B := by omega
  have limit : 3*B+11*d+7 ≤ 6*p+5*q := by omega
  have bound : 11*d+5*q+6 ≤ 6*p+2*B := by omega
  omega

end Pebbling.Pentagon
