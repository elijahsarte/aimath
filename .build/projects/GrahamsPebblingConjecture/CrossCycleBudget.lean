import Std
namespace Pebbling

theorem cross_cycle_budget (n b e k mass low active heavy paid savings : Nat)
    (order : 34 ≤ n+b) (wide : 14 ≤ b) (room : 64 ≤ n+2*b)
    (odd : n+2*e ≤ mass)
    (route : mass ≤ max (n-1+4*k) (7+8*k)) (cap : k ≤ 7)
    (split : low+active+1 = b) (indep : 2*heavy ≤ b)
    (four : 4 ≤ k → heavy = 0) (six : 6 ≤ k → active = 0)
    (near : active ≤ paid+1) (rebate : low+paid ≤ savings+heavy) :
    e ≤ savings := by
  by_cases top : 6 ≤ k
  · have := six top
    have := four (by omega)
    omega
  by_cases middle : 4 ≤ k
  · have := four middle
    omega
  omega

end Pebbling
#print axioms Pebbling.cross_cycle_budget
