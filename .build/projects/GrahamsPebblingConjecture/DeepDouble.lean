import DeepRoutes
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r i j x y a b : V} {C : Config V}

theorem add_spare {B : Config V} (sub : B ≤ C) (zero : B a = 0) (live : 0 < C a) :
    B + pile a 1 ≤ C := by
  intro z
  by_cases e : z = a
  · subst z; simp [zero,pile]; omega
  simpa [pile,e] using (show B z ≤ C z from sub z)

theorem deep_double
    (pairs : pile i 2 + pile j 2 ≤ C) (di : Deep G r i) (dj : Deep G r j)
    (ne : x ≠ y) (ab : a ≠ b) (cx : 0 < C x) (cy : 0 < C y)
    (ca : 0 < C a) (cb : 0 < C b)
    (u : G.Adj i x) (v : G.Adj j y)
    (w : LastTwo G r x a) (z : LastTwo G r y b) :
    Produces G C (pile r 2) := by
  have supply := two_supplies pairs ne cx cy u.ne
    (fun eq => di.2.2 b (eq.symm ▸ z.1) z.2.1)
    (fun eq => dj.2.2 a (eq.symm ▸ w.1) w.2.1) v.ne
  have away (l : V) (e : G.Adj l r) :
      ((pile i 2 + pile x 1) + (pile j 2 + pile y 1)) l = 0 := by
    have li : l ≠ i := fun eq => di.2.1 (eq ▸ e)
    have lj : l ≠ j := fun eq => dj.2.1 (eq ▸ e)
    have lx : l ≠ x := fun eq => w.2.2 (eq ▸ e)
    have ly : l ≠ y := fun eq => z.2.2 (eq ▸ e)
    simp [pile,li,lj,lx,ly]
  have sub := add_spare (add_spare supply (away a w.2.1) ca)
    (a := b) (by rw [Pi.add_apply,away b z.2.1]; simp [pile,ab.symm]) cb
  have win := ((relay u w.1).add (relay v z.1)).add
    (Produces.of_le (le_refl (pile a 1 + pile b 1)))
  rw [add_add_add_comm (pile a 1) (pile b 1) (pile a 1) (pile b 1),
    RootTree.join_pile,RootTree.join_pile] at win
  have both := (Produces.move w.2.1).add (Produces.move z.2.1)
  rw [RootTree.join_pile] at both
  rw [add_assoc] at sub
  exact (Produces.of_le sub).trans (win.trans both)

end Pebbling
#print axioms Pebbling.deep_double
