import QuarterCases

namespace Pebbling.Row.Frame
open SimpleGraph Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

theorem quarter_cases (C D : Config I)
    (large : 16*f.quota D+12+f.units D < 4*f.off D)
    (sum : 16*(f.quota C+f.quota D)+24+f.units C+f.units D < 4*(f.off C+f.off D)) :
    f.Boost C D ∨ f.Boost D C ∨ Produces H D (pile t (D t+f.quota D+1)) := by
  obtain ⟨full,pair⟩ := f.exceeds D large
  by_cases donor : ∃ z, z ≠ t ∧ 2 ≤ C z
  · exact Or.inl (f.boost_full C D (by omega) full donor)
  right
  by_cases gateway : 2 ≤ D f.a ∨ 2 ≤ D f.b
  · exact Or.inr (f.gateway_bonus D (by omega) gateway)
  have far : 2 ≤ D f.i ∨ 2 ≤ D f.j := by omega
  have c := f.bounds C
  by_cases four : 4*f.quota C+4 = f.off C
  · left
    apply f.boost_full D C (by omega) four
    rcases far with h|h
    · exact ⟨_,f.it,h⟩
    exact ⟨_,f.jt,h⟩
  push Not at donor
  have ca := donor _ f.atgt.ne
  have cb := donor _ f.bt.ne
  have ci := donor _ f.it
  have cj := donor _ f.jt
  have three : 4*f.quota C+3 = f.off C := by omega
  by_cases both : C f.a = 1 ∧ C f.b = 1
  · exact f.corner C D three both.1 both.2 ci cj large sum
  have facts : C f.i = 1 ∧ C f.j = 1 ∧ f.near C = 1 ∧ f.quota C = 0 := by
    unfold near off at *
    omega
  left
  obtain ⟨hi,hj,one,zero⟩ := facts
  rcases far with h|h
  · refine ⟨f.i,f.it,h,by omega,?_⟩
    rw [zero,add_zero]
    exact f.add_far C hi hj one _ (Or.inl rfl)
  refine ⟨f.j,f.jt,h,by omega,?_⟩
  rw [zero,add_zero]
  exact f.add_far C hi hj one _ (Or.inr rfl)

theorem quarter_route (C D : Config I) {x y : V} (edge : G.Adj x y) :
    ∃ k l : ℕ, 4*(f.weight C+f.weight D) ≤ 16*(k+l)+24+f.units C+f.units D ∧
      Produces (H □ G) (layer x C + layer y D) (pile (t,x) k + pile (t,y) l) := by
  have c := f.bounds C
  have d := f.bounds D
  by_cases small : 4*(f.off C+f.off D) ≤ 16*(f.quota C+f.quota D)+24+f.units C+f.units D
  · have pay := ((f.regular C).layer G x).add ((f.regular D).layer G y)
    rw [layer_pile,layer_pile] at pay
    exact ⟨_,_,by unfold weight; omega,pay⟩
  have choice : f.Boost C D ∨ f.Boost D C ∨
      Produces H D (pile t (D t+f.quota D+1)) ∨ Produces H C (pile t (C t+f.quota C+1)) := by
    by_cases full : 16*f.quota D+12+f.units D < 4*f.off D
    · have := f.quarter_cases C D full (by omega)
      tauto
    have := f.quarter_cases D C (by omega) (by omega)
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
#print axioms Pebbling.Row.Frame.quarter_route
