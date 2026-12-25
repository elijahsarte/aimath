import OddAssist
import OddBalance

namespace Pebbling.OddArm
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t i a j b : I} {p : ℕ}

theorem fork
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t) (A X B Y T : Config V) (d e : ℕ)
    (price : 4*Fintype.card V ≤ 3*p+3*e+2) (positive : 1 ≤ e)
    (room : d ≤ p) (need : p ≤ (∑ z, T z)+d)
    (total : 4*p+d+e < ceilingMass X+ceilingMass A+ceilingMass Y+ceilingMass B)
    (weak : ceilingMass Y+ceilingMass B ≤ 2*p) :
    Produces (G □ H) (branch a i A X+branch b j B Y+layer t T) (pile (r,t) 2) := by
  by_cases rich : 2*p+2*d < ceilingMass X+ceilingMass A+pairMass A
  · refine (Produces.of_le ?_).trans (loan base two ia atgt A X T d (by omega) rich need)
    intro z
    simp only [Pi.add_apply]
    omega
  let q := 2*p-(ceilingMass Y+ceilingMass B)
  by_cases high : q+1 ≤ ∑ z, Row.gain (Y z) (X z)
  · refine (Produces.of_le ?_).trans (cross base two ia atgt ij jb bt A X B Y
      (q+1) high (by unfold q; omega) (by unfold q; omega))
    intro z
    simp only [Pi.add_apply]
    omega
  obtain ⟨Q,W,fit,ok,paid,avail,gain⟩ := allocation X Y B d
  obtain ⟨D,step,cost⟩ := shift (G := G) ij X Q fit
  have direct := cash (G := G) jb bt B (Y+Q) W ok
  have money := balance p _ d e _ _ _ _ _ _ _ _ _ price positive room total weak
    (expensive_pair_mass X) (expensive_pair_mass A) (by unfold q at high; omega) paid avail gain
  have win := loan base two ia atgt A D (W+T) (d-∑ z,W z) (by omega) (by omega)
    (by simp only [Pi.add_apply,sum_add_distrib]; omega)
  have move := ((Produces.of_le (le_refl (layer a A))).add step).add
    (Produces.of_le (le_refl (branch b j B Y)))
  rw [← add_assoc (layer a A),add_right_comm _ (layer j Q),add_assoc (layer a A + layer i D),
    show branch b j B Y+layer j Q = branch b j B (Y+Q) by unfold branch; rw [add_assoc,layer_add]] at move
  have spent := move.trans ((Produces.of_le le_rfl).add direct)
  have go := spent.add (Produces.of_le (le_refl (layer t T)))
  rw [add_assoc (layer a A + layer i D),← layer_add] at go
  exact go.trans win

end Pebbling.OddArm
#print axioms Pebbling.OddArm.fork
