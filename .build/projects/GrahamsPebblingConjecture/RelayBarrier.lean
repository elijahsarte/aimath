import Init.Omega

namespace Pebbling.Pentagon

def RelayArm (p d x y a u : Nat) : Prop :=
  a ≤ p ∧ u ≤ x ∧ x ≤ u+p ∧ p+d < x+a ∧ x+a ≤ 2*p ∧
    (x+y+a ≤ 3*p ∨ x+y+2*a+u ≤ 4*p)

def RelayFeasible (p d : Nat) : Prop :=
  ∃ x y a b u v, 2*p+d < x+y ∧ 4*p+d < x+y+a+b+u+v ∧
    RelayArm p d x y a u ∧ RelayArm p d y x b v

theorem relay_barrier (p d : Nat) : RelayFeasible p d ↔ d < 3*p/4 := by
  constructor
  · rintro ⟨x,y,a,b,u,v,far,mass,left,right⟩
    unfold RelayArm at left right
    omega
  intro h
  let q := 3*p/4
  have half : p ≤ 2*q := by unfold q; omega
  refine ⟨2*p-q,2*q,2*q-p,p-q,p-q,2*q,?_⟩
  unfold RelayArm
  unfold q at *
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.relay_barrier
