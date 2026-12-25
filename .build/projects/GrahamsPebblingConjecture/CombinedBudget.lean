import Init.Omega
namespace Pebbling.Pentagon

theorem combined_budget (p n d A B a b x y u v T F R L : Nat)
    (ea : p+d < x+a) (eb : p+d < y+b)
    (ca : a ≤ A) (cb : b ≤ B)
    (cap : x+u+y+2*A ≤ 4*p) (rev : y+v+x+2*B ≤ 4*p)
    (mass : 5*p+d ≤ x+u+y+v+A+B+T)
    (left : x+a+F ≤ 2*p) (right : y+b+R ≤ 2*p)
    (row : 5*p+d+3*T+4 ≤ 4*p+3*n+L)
    (charge : 2*(u+v+L)+3*T+3 ≤ 2*n+3*p+F+R) :
    23*d+23 ≤ 4*p+8*n := by
  have side : 2*p+2*d+2 ≤ x+y+a+b := by omega
  have arms : 2*(x+y+A+B)+u+v ≤ 8*p := by omega
  clear ea eb cap rev
  have extra : F+R+2*d+2 ≤ 2*p := by omega
  clear left right
  have upper : 2*(u+v)+9*T+2*p+4*d+13 ≤ 8*n+5*p := by
    clear mass side arms ca cb
    omega
  clear row charge extra
  have lower : 2*p+2*d ≤ u+v+2*T := by omega
  have limit : 3*d+2 ≤ p+T := by omega
  clear mass side arms ca cb
  omega

end Pebbling.Pentagon
