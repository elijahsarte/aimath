import Init.Omega
namespace Pebbling.Pentagon

theorem bilateral_budget (p n d q A B a b x y u v T F R : Nat)
    (order : n ≤ p) (gap : p ≤ 2*d+1)
    (eq : x+q = p+1) (qa : d+q ≤ a) (near : a ≤ A)
    (cap : x+u+y+2*A ≤ 4*p) (far : 2*p+d < x+y)
    (arm : x+y+B ≤ 3*p)
    (gain : 2*d+3*A+x+2 ≤ 2*n+2*B+v)
    (mass : 5*p+d ≤ x+u+y+v+A+B+T)
    (left : x+a+F ≤ 2*p) (right : y+b+R ≤ 2*p)
    (charge : 2*u+3*v+2*a+2*B+4*T+4 ≤ 3*n+b+2*F+R+4*p) :
    p-B+2*q ≤ v ∧ p+2*(p-B)+4*q ≤ y+v := by
  have small : B+d < p := by omega
  have cheap : p+5*d+2*q+3 ≤ 2*n+2*B+v := by omega
  have bound : 4*(5*p+d)+4*(p+d+1)+4 ≤ 18*p+3*n+(y+v+2*B+4*x) := by
    clear arm cheap small near gain far
    omega
  constructor
  · clear mass charge left right bound cap
    omega
  clear mass charge left right cap gain cheap arm far
  omega

end Pebbling.Pentagon
