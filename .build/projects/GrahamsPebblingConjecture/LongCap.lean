import DeepTriple
namespace Pebbling
open Finset SimpleGraph

structure LongFailure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : V) (p : ℕ) (C : Config V) : Prop where
  base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r
  big : p < ceilingMass C
  fail : ¬ Produces G C (pile r 2)
  live : ∀ i, 2 ≤ C i → ∀ j, G.Adj i j → 0 < C j

namespace LongFailure
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i a : V} {p : ℕ} {C : Config V} (h : LongFailure G r p C)
include h

theorem deep (hi : 2 ≤ C i) : Deep G r i := by
  obtain ⟨z,d,w⟩ := radius_small (order_le_rooted_sufficient r h.base) h.base h.big h.fail
  refine ⟨fun e => ?_,d i hi,fun a x y => ?_⟩
  · subst i; omega
  have := h.live i hi a x
  have := (w i a hi x y).1
  omega

theorem cap (size : p+7 ≤ ∑ z,C z)
    (S : Finset V) (paths : ∀ i ∈ S, 2 ≤ C i ∧ LongWay G r i a) :
    (∑ i ∈ S,C i/2) ≤ 2 := by
  by_cases b : S.Nonempty
  · obtain ⟨i,hi⟩ := b
    obtain ⟨ci,x,u,w⟩ := paths i hi
    apply triple_cap h.base h.fail size (h.live i ci x u) w
    intro j hj
    by_cases same : i = j
    · exact same ▸ u
    obtain ⟨cj,y,v,z⟩ := paths j hj
    by_cases eq : x = y
    · exact eq.symm ▸ v
    exfalso
    apply fork_payment h.base h.fail (by omega) _ (h.deep ci) (h.deep cj) eq
      (h.live i ci x u) (h.live j cj y v) u v w.1 z.1 w.2.1
    intro k
    by_cases id : k = i
    · subst k; simp [pile,same,ci]
    by_cases jd : k = j
    · subst k; simp [pile,Ne.symm same,cj]
    simp [pile,id,jd]
  simp [not_nonempty_iff_eq_empty.mp b]

end LongFailure
end Pebbling
#print axioms Pebbling.LongFailure.cap
