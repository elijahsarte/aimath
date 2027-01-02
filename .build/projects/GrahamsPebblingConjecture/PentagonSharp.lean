import RowExact
import PentagonDemand

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t a i j b : V}

theorem sharp_demand
    (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (ti : ¬ G.Adj i t) (bi : ¬ G.Adj i b) (ja : ¬ G.Adj a j)
    (ba : ¬ G.Adj a b) (tj : ¬ G.Adj j t)
    (k : ℕ) : ∃ C : Config V, (∑ x, C x) = 4*k+4 ∧
      ceilingMass C = max 4 (2*k+3) ∧ ¬ Produces G C (pile t (k+1)) := by
  let C : Config V := fun v => if v = i then (if k = 0 then 1 else 4*k+3)
    else if v = j then 1 else if v = t then 0 else if k = 0 then 1 else 0
  have all : (univ : Finset V) = {i,j,a,b,t} := by
    ext x
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover x
    tauto
  have decomp (f : V → ℕ) : (∑ x, f x) = f i+(f j+(f a+(f b+f t))) := by
    rw [all]
    simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset V) by simp [ij.ne,ia.ne,ib,it]),
      sum_insert (show j ∉ ({a,b,t} : Finset V) by simp [aj.symm,jb.ne,jt]),
      sum_insert (show a ∉ ({b,t} : Finset V) by simp [ab,atgt.ne]),
      sum_insert (show b ∉ ({t} : Finset V) by simp [bt.ne]),sum_singleton]
  refine ⟨C,?_⟩
  rw [exact_deliveries ia atgt ij jb bt it ib aj ab jt cover ti bi ja ba tj]
  unfold ceilingMass
  rw [decomp,decomp]
  have ca : C a = if k = 0 then 1 else 0 := by simp [C,ia.ne.symm,aj,atgt.ne]
  have cb : C b = if k = 0 then 1 else 0 := by simp [C,ib.symm,jb.ne.symm,bt.ne]
  have ct : C t = 0 := by simp [C,it.symm,jt.symm]
  have ci : C i = if k = 0 then 1 else 4*k+3 := by simp [C]
  have cj : C j = 1 := by simp [C,ij.ne.symm]
  rw [ca,cb,ct,ci,cj]
  by_cases e : k = 0
  · subst k; decide
  simp only [e,ite_false,optimum,straight,arm,across]
  simp only [true_and]
  split_ifs <;> omega

end Pebbling.Row
#print axioms Pebbling.Row.sharp_demand
