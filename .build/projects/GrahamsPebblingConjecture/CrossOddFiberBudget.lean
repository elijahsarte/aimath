import Std

namespace Pebbling

theorem corner_odd_fiber_budget (root near far corner er ea eb ez : Nat)
    (hr : er ≤ 1) (hz : ez ≤ 1)
    (profile : (root+near+far+corner = 12 ∧ er+ea+eb+ez = 0) ∨
      (root+near+far+corner = 13 ∧ er+ea+eb+ez ≤ 1) ∨
      (root+near+far+corner = 14 ∧ er+ea+eb+ez ≤ 2) ∨
      (root+near+far+corner = 15 ∧ er+ea+eb+ez = 3)) :
    let extra := (corner-(7-eb))/2
    let F := far + min corner (7-eb) + extra
    let components := max 1 (eb-extra)
    8 ≤ 1-er + 2*root + near +
      if 7 ≤ F then (F+(7-ea)+1-components)/2
      else (F+(if ea ≤ 1 then 1 else 0))/2 := by
  dsimp
  split
  · omega
  · split <;> omega

end Pebbling
#print axioms Pebbling.corner_odd_fiber_budget
