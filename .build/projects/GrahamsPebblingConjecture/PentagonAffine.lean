import OddDegree

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d : ℕ}
    [DecidableRel H.Adj]

theorem pentagon_affine (f : Row.Frame G r)
    (degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card)
    (base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t)
    (high : 8*Fintype.card I+d+2 ≤ 4*p) :
    let P := 4*p+4*Fintype.card I-(d+3)
    (∀ C : Config (V × I), P ≤ ∑ z, C z → Solvable (G □ H) C (r,t)) ∧
    (∀ C : Config (V × I), P < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  constructor
  · intro C size
    exact Pentagon.degree_bound f degree base (by omega) C (by omega)
  · intro C size
    exact OddStock.degree_bound f degree (double_at_twice base) (by omega) C (by omega)

end Pebbling
#print axioms Pebbling.pentagon_affine
