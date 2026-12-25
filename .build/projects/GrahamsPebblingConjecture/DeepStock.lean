import DeepDouble
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i x a : V} {C : Config V} {p : ℕ}

theorem pair_units (size : Fintype.card V+3 ≤ ∑ z,C z) :
    ∃ i j, 2 ≤ C i ∧ 2 ≤ C j ∧ pile i 2 + pile j 2 ≤ C := by
  have find (B : Config V) (big : Fintype.card V < ∑ z,B z) : ∃ i, 2 ≤ B i := by
    by_contra! h
    have le := sum_le_sum (s := univ) (g := fun _ => 1)
      (fun i _ => show B i ≤ 1 by have := h i; omega)
    simp at le
    omega
  obtain ⟨i,hi⟩ := find C (by omega)
  have rem := (remove_pair_mass C i hi).1
  obtain ⟨j,hj⟩ := find (C-pile i 2) (by omega)
  rw [Pi.sub_apply] at hj
  refine ⟨i,j,hi,by omega,?_⟩
  intro z
  by_cases e : z = j
  · subst z; simp only [Pi.add_apply,pile,ite_true] at hj ⊢; omega
  by_cases g : z = i
  · subst z; simp [pile,e,hi]
  simp [pile,e,g]

theorem gateway_zero (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (fail : ¬ Produces G C (pile r 2)) (size : p+4 ≤ ∑ z,C z)
    (hi : 2 ≤ C i) (deep : Deep G r i)
    (cx : 0 < C x) (u : G.Adj i x) (w : LastTwo G r x a) : C a = 0 := by
  by_contra! h
  have sub : pile i 2 ≤ C := by
    intro z
    by_cases e : z = i <;> simp [pile,e,hi]
  have ai : a ≠ i := fun eq => deep.2.1 (eq ▸ w.2.1)
  have fit := add_spare (add_spare sub (by simp [pile,u.ne.symm]) cx)
    (by simp [pile,ai,w.1.ne.symm]) (show 0 < C a by omega)
  have first := (relay u w.1).add (Produces.of_le (le_refl (pile a 1)))
  rw [RootTree.join_pile] at first
  apply short_payment base fail _ fit (first.trans (Produces.move w.2.1))
  simpa [Pi.add_apply,sum_add_distrib,pile] using size

end Pebbling
#print axioms Pebbling.pair_units
#print axioms Pebbling.gateway_zero
