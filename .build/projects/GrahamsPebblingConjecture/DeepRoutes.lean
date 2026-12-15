import OddMinimal
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r i j x y a b : V} {C : Config V}

def Deep (G : SimpleGraph V) (r i : V) :=
  i ≠ r ∧ ¬ G.Adj i r ∧ ∀ w, G.Adj i w → ¬ G.Adj w r

def LastTwo (G : SimpleGraph V) (r x a : V) :=
  G.Adj x a ∧ G.Adj a r ∧ ¬ G.Adj x r

def LongWay (G : SimpleGraph V) (r i a : V) :=
  ∃ x, G.Adj i x ∧ LastTwo G r x a

def Forked (G : SimpleGraph V) (r : V) :=
  ∀ i, Deep G r i →
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ LongWay G r i b ∧ LongWay G r i c ∧
      ∀ z, ∃ x, x ≠ z ∧ G.Adj i x ∧ LastTwo G r x a

theorem two_supplies (pairs : pile i 2 + pile j 2 ≤ C)
    (ne : x ≠ y) (cx : 0 < C x) (cy : 0 < C y)
    (ix : i ≠ x) (iy : i ≠ y) (jx : j ≠ x) (jy : j ≠ y) :
    (pile i 2 + pile x 1) + (pile j 2 + pile y 1) ≤ C := by
  intro z
  have h : (pile i 2 + pile j 2) z ≤ C z := pairs z
  by_cases u : z = x
  · subst z; simp [pile,ix.symm,jx.symm,ne]; omega
  by_cases v : z = y
  · subst z; simp [pile,iy.symm,jy.symm,ne.symm]; omega
  simpa [pile,u,v] using h

theorem relay (e : G.Adj i x) (w : G.Adj x a) :
    Produces G (pile i 2 + pile x 1) (pile a 1) := by
  have step := (Produces.move e).add (Produces.of_le (le_refl (pile x 1)))
  rw [RootTree.join_pile] at step
  exact step.trans (Produces.move w)

theorem fork_payment [Fintype V] {p : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (fail : ¬ Produces G C (pile r 2)) (size : p+6 ≤ ∑ z,C z)
    (pairs : pile i 2 + pile j 2 ≤ C) (di : Deep G r i) (dj : Deep G r j)
    (ne : x ≠ y) (cx : 0 < C x) (cy : 0 < C y)
    (u : G.Adj i x) (v : G.Adj j y) (w : G.Adj x a) (z : G.Adj y a)
    (edge : G.Adj a r) : False := by
  have available := two_supplies pairs ne cx cy u.ne
    (fun eq => di.2.2 a (eq.symm ▸ z) edge) (fun eq => dj.2.2 a (eq.symm ▸ w) edge) v.ne
  have first := (relay u w).add (relay v z)
  rw [RootTree.join_pile] at first
  apply short_payment base fail _ available (first.trans (Produces.move edge))
  simpa [Pi.add_apply,sum_add_distrib,pile] using size

end Pebbling
#print axioms Pebbling.fork_payment
