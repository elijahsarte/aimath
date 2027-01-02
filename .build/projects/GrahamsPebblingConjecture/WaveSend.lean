import WaveLimit
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r a b x y : V} {U : Config V}

theorem wave_send (edge : ∀ z, 0 < U z → G.Adj z x) :
    Produces G (U+U) (pile x (∑ z,U z)) := by
  have eq : U+U = ∑ z,pile z (2*U z) := by
    ext v
    simp [pile,two_mul]
  have out : pile x (∑ z,U z) = ∑ z,pile x (U z) := by
    ext v
    by_cases e : v = x <;> simp [pile,e]
  rw [eq,out]
  apply Produces.sum
  intro z _
  by_cases h : 0 < U z
  · exact Produces.pairs (edge z h) _
  apply Produces.of_le
  intro t
  simp [pile,Nat.eq_zero_of_not_pos h]

theorem wave_divide (count : (∑ z,U z) = 4)
    (left : ∀ z, 0 < U z → G.Adj z x)
    (right : ∀ z, 0 < U z → G.Adj z y) :
    Produces G (U+U) (pile x 1 + pile y 3) := by
  obtain ⟨A,sub,mass⟩ := subconfig_of_size U 1 (by omega)
  let B := U-A
  have eq : A+B = U := by
    ext z
    exact Nat.add_sub_of_le (sub z)
  have size := congrArg (fun T : Config V => ∑ z,T z) eq
  simp only [Pi.add_apply,sum_add_distrib] at size
  have ship := (wave_send (U := A) (fun z h => left z (h.trans_le (sub z)))).add
    (wave_send (U := B) (fun z h => right z (h.trans_le (Nat.sub_le _ _))))
  rw [add_add_add_comm,eq,mass,show (∑ z,B z) = 3 by omega] at ship
  exact ship

omit [Fintype V] in
theorem wave_four (w : LastTwo G r x a) : Produces G (pile x 4) (pile r 1) :=
  (Produces.pairs w.1 2).trans (Produces.move w.2.1)

omit [Fintype V] in
theorem wave_finish (w : LastTwo G r x a) (s : LastTwo G r y b) :
    Produces G ((pile x 1+pile y 1)+(pile x 1+pile y 3)+pile a 1) (pile r 2) := by
  rw [add_add_add_comm,RootTree.join_pile,RootTree.join_pile,add_right_comm]
  have hit := (Produces.move w.1).add (Produces.of_le (le_refl (pile a 1)))
  rw [RootTree.join_pile] at hit
  have win := (hit.trans (Produces.move w.2.1)).add (wave_four s)
  rw [RootTree.join_pile] at win
  exact win

end Pebbling
#print axioms Pebbling.wave_divide
#print axioms Pebbling.wave_finish
