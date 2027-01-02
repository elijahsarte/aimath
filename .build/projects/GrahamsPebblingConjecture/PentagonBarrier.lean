import Init.Omega

namespace Pebbling.Pentagon

/-- The scalar inequalities for a single arm. The variables are the
far costs x,y, the adjacent cost a and the pair count u at x. -/
def Arm (p n d x y a u : Nat) : Prop :=
  a ≤ p ∧ u ≤ x ∧ x ≤ u+n ∧ p+d < x+a ∧ x+a ≤ 2*p ∧
    (u+a < p ∨ x+y+a ≤ 3*p)

def Survives (p n d : Nat) : Prop :=
  ∃ x y a b u v, 2*p+d < x+y ∧ Arm p n d x y a u ∧ Arm p n d y x b v

theorem exact_barrier {p n d : Nat} (hn : n ≤ p) :
    Survives p n d ↔ d < max (2*p/3) (n-1) := by
  constructor
  · rintro ⟨x,y,a,b,u,v,h,ha,hb⟩
    unfold Arm at ha hb
    omega
  intro h
  by_cases small : d+1 < n
  · refine ⟨p+d+1,p+d+1,0,0,p+d+1-n,p+d+1-n,?_⟩
    unfold Arm
    omega
  refine ⟨p+d/2+1,p+(d+1)/2,d-d/2,d+1-(d+1)/2,p+d/2+1,p+(d+1)/2,?_⟩
  unfold Arm
  omega

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.exact_barrier
