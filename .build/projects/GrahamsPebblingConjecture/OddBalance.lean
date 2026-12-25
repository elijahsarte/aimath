import Init.Omega
namespace Pebbling.OddArm

theorem balance (p n d e x a u c y b F h w : Nat)
    (price : 4*n ≤ 3*p+3*e+2) (positive : 1 ≤ e)
    (room : d ≤ p) (total : 4*p+d+e < x+a+y+b)
    (weak : y+b ≤ 2*p) (pairs : x ≤ u+n) (near : a ≤ c+n)
    (short : F ≤ 2*p-(y+b))
    (use : w ≤ h) (avail : h ≤ d)
    (gain : h = d ∨ u+y+b+w ≤ 2*n+2*F+2*h) :
    2*p+2*(d-h)+w < x+a+c := by
  have rich : 2*p+d+e+(2*p-(y+b)) < x+a := by omega
  by_cases full : h = d
  · omega
  have high : u+y+b+w ≤ 2*n+2*F+2*h := by omega
  have limit : 4*p+2*e+2 ≤ 4*n+(2*p-(y+b)) ∨
      2*p+2*(d-h)+w < x+a+c := by omega
  omega

end Pebbling.OddArm
