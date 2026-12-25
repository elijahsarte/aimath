import PoolFailure
namespace Pebbling.OddFailure
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)} {X : Finset I} (h : OddFailure G r p H t C X)
include h

theorem unique_two {u v i j : I} (hi : i ∈ X) (hj : j ∈ X)
    (fi : ¬ H.Adj i t) (fj : ¬ H.Adj j t)
    (ut : H.Adj u t) (vt : H.Adj v t)
    (left : gateways H t i ⊆ {u,v}) (right : gateways H t j ⊆ {u,v}) : i = j := by
  classical
  by_contra ne
  let L := X.filter fun k => ¬ H.Adj k t ∧ gateways H t k ⊆ {u,v}
  have m : i ∈ L := mem_filter.mpr ⟨hi,fi,left⟩
  have n : j ∈ L := mem_filter.mpr ⟨hj,fj,right⟩
  have both (k) (hk : k ∈ L) : u ≠ v ∧ H.Adj k u ∧ H.Adj k v := by
    obtain ⟨hx,f,sub⟩ := mem_filter.mp hk
    obtain ⟨a,b,ab,ta,tb,ak,bk⟩ := h.ways k (h.distinct hx) f
    have x := sub ((mem_gateways a).mpr ⟨ak.symm,ta.symm⟩)
    have y := sub ((mem_gateways b).mpr ⟨bk.symm,tb.symm⟩)
    simp only [mem_insert,mem_singleton] at x y
    rcases x with e|e <;> rcases y with d|d <;> subst a <;> subst b <;>
      first | exact (ab rfl).elim | exact ⟨ab,ak.symm,bk.symm⟩ | exact ⟨ab.symm,bk.symm,ak.symm⟩
  apply h.pool_impossible (filter_subset _ _) m n ne (both i m).1 ut vt
    (fun k hk => (both k hk).2) (fun k hk => h.heavy k (mem_filter.mp hk).1 (mem_filter.mp hk).2.1)
  intro k hk far
  obtain ⟨kx,out⟩ := mem_sdiff.mp hk
  have escape : ¬ gateways H t k ⊆ {u,v} := fun sub => out (mem_insert_of_mem
    (mem_insert_of_mem (show k ∈ L from mem_filter.mpr ⟨kx,far,sub⟩)))
  obtain ⟨a,ha,off⟩ := not_subset.mp escape
  obtain ⟨ka,at'⟩ := (mem_gateways a).mp ha
  have al : a ∉ L := fun z => (mem_filter.mp z).2.1 at'
  simp at off
  exact ⟨a,mem_sdiff.mpr ⟨h.near a at',fun hm => al ((mem_insert.mp ((mem_insert.mp hm).resolve_left off.1)).resolve_left off.2)⟩,ka,at'⟩

end Pebbling.OddFailure
#print axioms Pebbling.OddFailure.unique_two
