import JointPair

namespace Pebbling.Row.Frame
open SimpleGraph Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

def tax (C : Config I) :=
  if C f.a = 1 ∧ C f.b = 1 ∧ 4*f.quota C+3 ≤ f.off C then 1 else 0

theorem tax_route (C D : Config I) {x y : V} (edge : G.Adj x y) :
    ∃ k l : ℕ, f.weight C+f.weight D ≤ 4*(k+l)+6+f.tax C+f.tax D ∧
      Produces (H □ G) (layer x C + layer y D) (pile (t,x) k + pile (t,y) l) := by
  have c := f.bounds C
  have d := f.bounds D
  by_cases small : f.off C+f.off D ≤ 4*(f.quota C+f.quota D)+6+f.tax C+f.tax D
  · have pay := ((f.regular C).layer G x).add ((f.regular D).layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  by_cases gc : 2 ≤ C f.a ∨ 2 ≤ C f.b
  · have pay := ((f.gateway_bonus C (by omega) gc).layer G x).add ((f.regular D).layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  by_cases gd : 2 ≤ D f.a ∨ 2 ≤ D f.b
  · have pay := ((f.regular C).layer G x).add ((f.gateway_bonus D (by omega) gd).layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  have ce : f.tax C = f.joint C := by
    have h : 4*f.quota C+3 ≤ f.off C := by omega
    unfold tax joint
    split <;> omega
  have de : f.tax D = f.joint D := by
    have h : 4*f.quota D+3 ≤ f.off D := by omega
    unfold tax joint
    split <;> omega
  rw [ce,de]
  exact f.joint_route C D edge

end Pebbling.Row.Frame
