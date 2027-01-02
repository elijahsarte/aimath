import RowFrame

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

def Boost (C D : Config I) : Prop :=
  ∃ z, z ≠ t ∧ 2 ≤ C z ∧ 4*f.quota C+3 ≤ f.off C ∧
    Produces H (D+pile z 1) (pile t (D t+f.quota D+1))

theorem boost_full (C D : Config I) (c : 4*f.quota C+3 ≤ f.off C)
    (d : 4*f.quota D+4 = f.off D) (pair : ∃ z, z ≠ t ∧ 2 ≤ C z) : f.Boost C D := by
  obtain ⟨z,hz,h⟩ := pair
  refine ⟨z,hz,h,c,?_⟩
  have big : 4*(f.quota D+1) < f.off (D+pile z 1) := by
    rw [f.off_add,f.delta z hz]
    omega
  have hit := f.route _ (Or.inr big)
  simpa only [Pi.add_apply,pile,hz.symm,ite_false,add_zero,add_assoc] using hit

theorem boost_cases (C D : Config I)
    (big : 8*(f.quota C+f.quota D)+12+f.near C+f.near D < 2*(f.off C+f.off D))
    (d : 4*f.quota D+4 = f.off D) : f.Boost C D ∨ f.Boost D C := by
  have bc := f.bounds C
  have c : 4*f.quota C+3 ≤ f.off C := by omega
  by_cases has : ∃ z, z ≠ t ∧ 2 ≤ C z
  · exact Or.inl (f.boost_full C D c d has)
  push Not at has
  have ai := has _ f.atgt.ne
  have bi := has _ f.bt.ne
  have ci := has _ f.it
  have cj := has _ f.jt
  right
  by_cases full : 4*f.quota C+4 = f.off C
  · apply f.boost_full D C (by omega) full
    by_contra! no
    have da := no _ f.atgt.ne
    have db := no _ f.bt.ne
    have di := no _ f.it
    have dj := no _ f.jt
    unfold off near at *
    omega
  have one : f.near C = 1 := by unfold off near at *; omega
  have flat : f.quota C = 0 := by unfold off at c; omega
  have hi : C f.i = 1 := by unfold off near at *; omega
  have hj : C f.j = 1 := by unfold off near at *; omega
  have far : 2 ≤ D f.i ∨ 2 ≤ D f.j := by unfold off near at *; omega
  rcases far with h|h
  · refine ⟨f.i,f.it,h,by omega,?_⟩
    rw [flat,add_zero]
    exact f.add_far C hi hj one _ (Or.inl rfl)
  refine ⟨f.j,f.jt,h,by omega,?_⟩
  rw [flat,add_zero]
  exact f.add_far C hi hj one _ (Or.inr rfl)

theorem boost_transfer (C D : Config I) {x y : V} (edge : G.Adj x y) (h : f.Boost C D) :
    Produces (H □ G) (layer x C + layer y D)
      (pile (t,x) (C t + f.quota C) + pile (t,y) (D t + f.quota D + 1)) := by
  obtain ⟨z,hz,pair,large,hit⟩ := h
  have send := (f.donor C large z hz pair).layer G x
  rw [layer_add,layer_pile,layer_pile] at send
  have move := Produces.move (G := H □ G)
    (show (H □ G).Adj (z,x) (z,y) from boxProd_adj_right.mpr edge)
  have step := send.trans ((Produces.of_le (le_refl _)).add move)
  have both := step.add (Produces.of_le (le_refl (layer y D)))
  rw [add_assoc,add_comm (pile (z,y) 1)] at both
  have done := hit.layer G y
  rw [layer_add,layer_pile,layer_pile] at done
  exact both.trans ((Produces.of_le (le_refl _)).add done)

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.boost_cases
#print axioms Pebbling.Row.Frame.boost_transfer
