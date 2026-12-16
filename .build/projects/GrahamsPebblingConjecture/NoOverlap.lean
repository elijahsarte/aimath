import TrapGate
namespace Pebbling.OddFailure
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)} {X : Finset I} (h : OddFailure G r p H t C X)
include h

theorem overlap {u v i j : I} (hi : i ∈ X) (hj : j ∈ X)
    (ci : p < layerCost C i) (cj : p < layerCost C j) (uv : u ≠ v)
    (ut : H.Adj u t) (vt : H.Adj v t)
    (iu : H.Adj i u) (iv : H.Adj i v) (ju : H.Adj j u) (jv : H.Adj j v) : i = j := by
  classical
  by_contra ne
  let L := X.filter fun k => p < layerCost C k ∧ H.Adj k u ∧ H.Adj k v
  have m : i ∈ L := mem_filter.mpr ⟨hi,ci,iu,iv⟩
  have n : j ∈ L := mem_filter.mpr ⟨hj,cj,ju,jv⟩
  apply h.pool_impossible (filter_subset _ _) m n ne uv ut vt
    (fun _ hk => (mem_filter.mp hk).2.2) (fun _ hk => (mem_filter.mp hk).2.1)
  intro k hk far
  obtain ⟨kx,out⟩ := mem_sdiff.mp hk
  obtain ⟨a,b,ab,ta,tb,ak,bk⟩ := h.ways k (h.distinct kx) far
  have get (w) (wt : H.Adj w t) (kw : H.Adj k w) (off : w ∉ ({u,v} : Finset I)) :
      ∃ w ∈ X \ insert u (insert v L), H.Adj k w ∧ H.Adj w t := by
    have al : w ∉ L := fun z => h.far (mem_filter.mp z).2.1 wt
    simp at off
    exact ⟨w,mem_sdiff.mpr ⟨h.near w wt,fun hm => al ((mem_insert.mp
      ((mem_insert.mp hm).resolve_left off.1)).resolve_left off.2)⟩,kw,wt⟩
  by_cases ha : a ∈ ({u,v} : Finset I)
  · by_cases hb : b ∈ ({u,v} : Finset I)
    · exfalso
      apply out
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨kx,h.heavy k kx far,?_⟩
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with e|e <;> rcases hb with d|d <;> subst a <;> subst b <;>
        first | exact (ab rfl).elim | exact ⟨ak.symm,bk.symm⟩ | exact ⟨bk.symm,ak.symm⟩
    exact get b tb.symm bk.symm hb
  exact get a ta.symm ak.symm ha

theorem price {i u : I} (hi : i ∈ X) (ci : p < layerCost C i) (hu : u ∈ gateways H t i) :
    layerCost C i + layerCost C u ≤ 2*p := by
  by_contra! big
  obtain ⟨iu,ut⟩ := (mem_gateways u).mp hu
  obtain ⟨a,b,ab,ta,tb,ai,bi⟩ := h.ways i (h.distinct hi) (h.far ci)
  have ex : ∃ v, u ≠ v ∧ H.Adj i v ∧ H.Adj v t := by
    by_cases e : u = a
    · exact ⟨b,e.symm ▸ ab,bi.symm,tb.symm⟩
    exact ⟨a,e,ai.symm,ta.symm⟩
  obtain ⟨v,uv,iv,vt⟩ := ex
  let Y : Finset I := {u,v,i}
  have sub : Y ⊆ X := insert_subset (h.near u ut)
    (insert_subset (h.near v vt) (singleton_subset_iff.mpr hi))
  have pay : Solvable (G □ H) (branchStock C Y) (r,t) := by
    by_contra fail
    have bound := gateway_charge h.base h.two _ fail iu ut
    have eq (z) (hz : z ∈ Y) : layerCost (branchStock C Y) z = layerCost C z := by
      simp [layerCost,branchStock,hz]
    rw [eq i (by simp [Y]),eq u (by simp [Y])] at bound
    omega
  apply h.bad
  apply branch_split h.base h.two sub
    (square_branch h.base h.two uv (h.distinct hi) ut.symm vt.symm iu.symm iv.symm) _ pay h.rich
  intro k hk far
  obtain ⟨kx,out⟩ := mem_sdiff.mp hk
  obtain ⟨x,y,xy,tx,ty,xk,yk⟩ := h.ways k (h.distinct kx) far
  have escape : ¬ gateways H t k ⊆ {u,v} := by
    intro z
    have xx := z ((mem_gateways x).mpr ⟨xk.symm,tx.symm⟩)
    have yy := z ((mem_gateways y).mpr ⟨yk.symm,ty.symm⟩)
    have pair : H.Adj k u ∧ H.Adj k v := by
      simp only [mem_insert,mem_singleton] at xx yy
      rcases xx with e|e <;> rcases yy with d|d <;> subst x <;> subst y <;>
        first | exact (xy rfl).elim | exact ⟨xk.symm,yk.symm⟩ | exact ⟨yk.symm,xk.symm⟩
    have eq := h.overlap kx hi (h.heavy k kx far) ci uv ut vt pair.1 pair.2 iu iv
    exact out (by simp [Y,eq])
  obtain ⟨w,hw,off⟩ := not_subset.mp escape
  obtain ⟨kw,wt⟩ := (mem_gateways w).mp hw
  simp at off
  have wi : w ≠ i := fun e => h.far ci (e ▸ wt)
  exact ⟨w,mem_sdiff.mpr ⟨h.near w wt,by simp [Y,off.1,off.2,wi]⟩,kw,wt⟩

end Pebbling.OddFailure
#print axioms Pebbling.OddFailure.overlap
#print axioms Pebbling.OddFailure.price
