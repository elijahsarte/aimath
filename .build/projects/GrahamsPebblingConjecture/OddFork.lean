import OddArm
import RowCascade

namespace Pebbling.OddArm
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t i a j b : I} {p : ℕ}

theorem loan
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (A X T : Config V) (k : ℕ)
    (big : 2*p+k < ceilingMass X+ceilingMass A)
    (rich : 2*p+2*k < ceilingMass X+ceilingMass A+pairMass A)
    (need : p ≤ (∑ z, T z)+k) :
    Produces (G □ H) (branch a i A X+layer t T) (pile (r,t) 2) := by
  let n := min k (pairMass A)
  obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun z => A z/2) n (min_le_right _ _)
  obtain ⟨D,step,cost⟩ := shift (G := G) atgt A Q fit
  obtain ⟨W,sz,go⟩ := feed base two ia atgt D X (k-n) (by unfold n at *; omega)
  have move := (step.add (Produces.of_le (le_refl (layer i X)))).add
    (Produces.of_le (le_refl (layer t T)))
  rw [add_right_comm (layer a D),add_assoc (layer a D + layer i X),← layer_add] at move
  have next := go.add (Produces.of_le (le_refl (layer t (Q+T))))
  rw [add_assoc,← layer_add] at next
  have enough : p ≤ ∑ z, (W+(Q+T)) z := by
    simp only [Pi.add_apply,sum_add_distrib]
    omega
  have done := (base _ enough).layer H t
  rw [layer_pile] at done
  have pair := (Produces.of_le (le_refl (pile (r,t) 1))).add done
  rw [RootTree.join_pile] at pair
  exact move.trans (next.trans pair)

theorem cross
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t) (A X B Y : Config V) (k : ℕ)
    (enough : k ≤ ∑ z, Row.gain (Y z) (X z))
    (high : 2*p+2*k < ceilingMass X+ceilingMass A)
    (low : 2*p < ceilingMass Y+ceilingMass B+k) :
    Produces (G □ H) (branch a i A X+branch b j B Y) (pile (r,t) 2) := by
  obtain ⟨W,fit,size⟩ := subconfig_of_size (fun z => Row.gain (Y z) (X z)) k enough
  let Q := fun z => min (2*W z) (X z/2)
  obtain ⟨D,step,cost⟩ := shift (G := G) ij X Q (fun _ => min_le_right _ _)
  have le : (∑ z, Q z) ≤ 2*k := by
    rw [← size,mul_sum]
    exact sum_le_sum fun _ _ => min_le_left _ _
  have left := finish base two ia atgt A D (by omega)
  have gain : ceilingMass (Y+Q) = ceilingMass Y+k := by
    rw [← size]
    unfold ceilingMass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    have h : W z ≤ Row.gain (Y z) (X z) := fit z
    unfold Row.gain at h
    simp only [Pi.add_apply,Q]
    omega
  have right := finish base two jb bt B (Y+Q) (by omega)
  have pay := left.add right
  rw [RootTree.join_pile] at pay
  have move := ((Produces.of_le (le_refl (layer a A))).add step).add
    (Produces.of_le (le_refl (branch b j B Y)))
  rw [← add_assoc (layer a A),add_right_comm _ (layer j Q),add_assoc (layer a A + layer i D),
    show branch b j B Y+layer j Q = branch b j B (Y+Q) by unfold branch; rw [add_assoc,layer_add]] at move
  exact move.trans pay

end Pebbling.OddArm

#print axioms Pebbling.OddArm.loan
#print axioms Pebbling.OddArm.cross
