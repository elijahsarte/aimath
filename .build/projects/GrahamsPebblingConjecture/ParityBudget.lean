import Init.Omega

namespace Pebbling.Pentagon

theorem parity_budget (p n d q A B x y u v T : Nat)
    (order : n ≤ p) (gap : 17*p ≤ 31*d+14)
    (eq : x+q = p+1) (qa : d+q ≤ A)
    (cap : x+u+y+2*A ≤ 4*p) (far : 2*p+d < x+y)
    (arm : x+y+B ≤ 3*p)
    (gain : 2*d+3*A+x+2 ≤ 2*n+2*B+v)
    (mass : 5*p+d ≤ x+u+y+v+A+B+T)
    (row : 2*(5*p+d+3*T)+8 ≤ 8*p+6*n+A+B) :
    x+2*q ≤ v+u ∧ p-B+2*q ≤ v ∧ p+2*(p-B)+4*q ≤ y+v := by
  have lim : 2*A+d+1 ≤ 2*p := by omega
  have both : 7*p+9*d+9 ≤ 6*(u+v)+7*A := by omega
  constructor
  · by_cases lack : x+2*q ≤ v+u
    · exact lack
    have high : 3*A+4*d+5 ≤ 4*p+2*q := by omega
    have low : p+9*d+9 ≤ 7*A+6*q := by omega
    have small : q+7*d+5 ≤ 4*p := by omega
    omega
  constructor <;> omega

end Pebbling.Pentagon
