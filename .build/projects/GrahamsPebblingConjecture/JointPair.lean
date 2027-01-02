import CascadeRows

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

def joint (C : Config I) := min (C f.a) (C f.b)

theorem gateway_bonus (C : Config I) (large : 4*f.quota C+3 ≤ f.off C)
    (pair : 2 ≤ C f.a ∨ 2 ≤ C f.b) :
    Produces H C (pile t (C t+f.quota C+1)) := by
  have h : ∃ z, H.Adj z t ∧ 2 ≤ C z := by
    rcases pair with h|h
    · exact ⟨_,f.atgt,h⟩
    exact ⟨_,f.bt,h⟩
  obtain ⟨z,edge,k⟩ := h
  have go := (f.donor C large z edge.ne k).trans
    ((Produces.of_le le_rfl).add (Produces.move edge))
  rwa [RootTree.join_pile] at go

theorem joint_cases (C D : Config I)
    (big : 4*(f.quota C+f.quota D)+6+f.joint C+f.joint D < f.off C+f.off D)
    (full : 4*f.quota D+4 = f.off D) :
    f.Boost C D ∨ f.Boost D C ∨ Produces H D (pile t (D t+f.quota D+1)) := by
  have c := f.bounds C
  by_cases pair : ∃ z, z ≠ t ∧ 2 ≤ C z
  · exact Or.inl (f.boost_full C D (by omega) full pair)
  right
  by_cases gateway : 2 ≤ D f.a ∨ 2 ≤ D f.b
  · exact Or.inr (f.gateway_bonus D (by omega) gateway)
  left
  push Not at pair
  have ca := pair _ f.atgt.ne
  have cb := pair _ f.bt.ne
  have ci := pair _ f.it
  have cj := pair _ f.jt
  by_cases four : 4*f.quota C+4 = f.off C
  · apply f.boost_full D C (by omega) four
    by_contra! no
    have da := no _ f.atgt.ne
    have db := no _ f.bt.ne
    have di := no _ f.it
    have dj := no _ f.jt
    unfold off joint at *
    omega
  have facts : C f.i = 1 ∧ C f.j = 1 ∧ f.near C = 1 ∧ f.quota C = 0 ∧
      (2 ≤ D f.i ∨ 2 ≤ D f.j) := by
    unfold near off joint at *
    omega
  obtain ⟨hi,hj,one,zero,far⟩ := facts
  rcases far with h|h
  · refine ⟨f.i,f.it,h,by omega,?_⟩
    rw [zero,add_zero]
    exact f.add_far C hi hj one _ (Or.inl rfl)
  refine ⟨f.j,f.jt,h,by omega,?_⟩
  rw [zero,add_zero]
  exact f.add_far C hi hj one _ (Or.inr rfl)

theorem joint_route (C D : Config I) {x y : V} (edge : G.Adj x y) :
    ∃ k l : ℕ, f.weight C+f.weight D ≤ 4*(k+l)+6+f.joint C+f.joint D ∧
      Produces (H □ G) (layer x C + layer y D) (pile (t,x) k + pile (t,y) l) := by
  have c := f.bounds C
  have d := f.bounds D
  by_cases small : f.off C+f.off D ≤ 4*(f.quota C+f.quota D)+6+f.joint C+f.joint D
  · have pay := ((f.regular C).layer G x).add ((f.regular D).layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  have choice : f.Boost C D ∨ f.Boost D C ∨
      Produces H D (pile t (D t+f.quota D+1)) ∨ Produces H C (pile t (C t+f.quota C+1)) := by
    by_cases full : 4*f.quota D+4 = f.off D
    · have := f.joint_cases C D (by omega) full
      tauto
    have := f.joint_cases D C (by omega) (by omega)
    tauto
  rcases choice with h|h|h|h
  · exact ⟨_,_,by unfold weight; omega,f.boost_transfer C D edge h⟩
  · have pay := f.boost_transfer D C edge.symm h
    rw [add_comm,add_comm (pile (t,y) _)] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  · have pay := ((f.regular C).layer G x).add (h.layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  have pay := (h.layer G x).add ((f.regular D).layer G y)
  rw [layer_pile,layer_pile] at pay
  exact ⟨_,_,by unfold weight; omega,pay⟩

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.joint_route
