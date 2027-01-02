import RowOdd

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t a i j b : V}

omit [Fintype V] in
theorem route_bound
    (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config V) (k : ℕ)
    (big : k ≤ C t + optimum (C a) (C i) (C j) (C b)) :
    Produces G C (pile t k) := by
  have hit := (Produces.of_le (le_refl (pile t (C t)))).add
    (optimum_attained ia atgt ij jb bt (C a) (C i) (C j) (C b))
  rw [RootTree.join_pile] at hit
  refine (Produces.of_le ?_).trans (hit.trans (Produces.of_le ?_))
  · intro x
    rcases cover x with rfl|rfl|rfl|rfl|rfl <;>
      simp [pile,it,it.symm,jt,jt.symm,ib,ib.symm,aj,aj.symm,ab,ab.symm,
        ia.ne,ia.ne.symm,ij.ne,ij.ne.symm,jb.ne,jb.ne.symm,atgt.ne,atgt.ne.symm,
        bt.ne,bt.ne.symm]
  intro x
  simp [pile]; split <;> omega

theorem odd_demand
    (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config V) (k : ℕ) (big : max 4 (2*k+3) < ceilingMass C) :
    Produces G C (pile t (k+1)) := by
  apply route_bound ia atgt ij jb bt it ib aj ab jt cover
  unfold ceilingMass at big
  have all : (univ : Finset V) = {i,j,a,b,t} := by
    ext z
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover z
    tauto
  rw [all] at big
  simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset V) by simp [ij.ne,ia.ne,ib,it]),
    sum_insert (show j ∉ ({a,b,t} : Finset V) by simp [aj.symm,jb.ne,jt]),
    sum_insert (show a ∉ ({b,t} : Finset V) by simp [ab,atgt.ne]),
    sum_insert (show b ∉ ({t} : Finset V) by simp [bt.ne]),sum_singleton] at big
  have h := odd_budget (C t) (C a) (C i) (C j) (C b)
  omega

theorem ordinary_demand
    (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config V) (k : ℕ) (big : 4*k < ∑ x, C x) :
    Produces G C (pile t k) := by
  apply route_bound ia atgt ij jb bt it ib aj ab jt cover
  have all : (univ : Finset V) = {i,j,a,b,t} := by
    ext z
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover z
    tauto
  rw [all] at big
  simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset V) by simp [ij.ne,ia.ne,ib,it]),
    sum_insert (show j ∉ ({a,b,t} : Finset V) by simp [aj.symm,jb.ne,jt]),
    sum_insert (show a ∉ ({b,t} : Finset V) by simp [ab,atgt.ne]),
    sum_insert (show b ∉ ({t} : Finset V) by simp [bt.ne]),sum_singleton] at big
  have bound (A X Y B : ℕ) : A+X+Y+B ≤ 4*optimum A X Y B+4 := by
    rcases cross_choice A X Y B with h|⟨hy,h⟩|⟨hx,h⟩
    · unfold optimum straight
      omega
    · unfold optimum
      unfold across; rw [ite_eq_left hy]
      omega
    unfold optimum
    unfold across; rw [ite_eq_left hx]
    omega
  have h := bound (C a) (C i) (C j) (C b)
  omega

end Pebbling.Row
#print axioms Pebbling.Row.ordinary_demand
#print axioms Pebbling.Row.odd_demand
