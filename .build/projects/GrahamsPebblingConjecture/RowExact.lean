import RowBalance

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t a i j b : V}

theorem exact_deliveries
    (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (ti : ¬ G.Adj i t) (bi : ¬ G.Adj i b) (ja : ¬ G.Adj a j)
    (ba : ¬ G.Adj a b) (tj : ¬ G.Adj j t)
    (C : Config V) (k : ℕ) :
    Produces G C (pile t k) ↔ k ≤ C t + optimum (C a) (C i) (C j) (C b) := by
  constructor
  · rintro ⟨D,m⟩
    obtain ⟨f,edge,bal⟩ := count_moves m
    have all : (univ : Finset V) = {i,j,a,b,t} := by
      ext x
      simp only [mem_univ,true_iff,mem_insert,mem_singleton]
      have := cover x
      tauto
    have refl (v : V) : f v v = 0 := edge v v (G.loopless.irrefl v)
    have zero {v w} (no : ¬ G.Adj v w) : f w v = 0 :=
      edge w v (fun e => no e.symm)
    have ht := bal t
    have ha := bal a
    have hi := bal i
    have hj := bal j
    have hb := bal b
    simp only [all,sum_insert (show i ∉ ({j,a,b,t} : Finset V) by simp [ij.ne,ia.ne,ib,it]),
      sum_insert (show j ∉ ({a,b,t} : Finset V) by simp [aj.symm,jb.ne,jt]),
      sum_insert (show a ∉ ({b,t} : Finset V) by simp [ab,atgt.ne]),
      sum_insert (show b ∉ ({t} : Finset V) by simp [bt.ne]),sum_singleton,
      refl,edge _ _ ti,zero ti,edge _ _ bi,zero bi,edge _ _ ja,zero ja,
      edge _ _ ba,zero ba,edge _ _ tj,zero tj,Pi.add_apply,pile,it,jt,atgt.ne,bt.ne,
      ite_true,ite_false] at ht ha hi hj hb
    exact flow_bound _ _ _ _ _ k (f a t) (f b t) (f i j) (f j i)
      (f a i) (f b j) (f t a) (f t b) (f i a) (f j b)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  intro big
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

end Pebbling.Row
#print axioms Pebbling.Row.exact_deliveries
