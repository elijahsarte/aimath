import DeepStock
namespace Pebbling
open Finset SimpleGraph

structure DeepFailure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : V) (p : ℕ) (C : Config V) : Prop where
  base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r
  fork : Forked G r
  big : p < ceilingMass C
  fail : ¬ Produces G C (pile r 2)
  live : ∀ i, 2 ≤ C i → ∀ j, G.Adj i j → 0 < C j

namespace DeepFailure
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i : V} {p : ℕ} {C : Config V} (h : DeepFailure G r p C)
include h

theorem order : Fintype.card V ≤ p := order_le_rooted_sufficient r h.base

theorem zero : C r = 0 := (radius_small h.order h.base h.big h.fail).1

theorem deep (hi : 2 ≤ C i) : Deep G r i := by
  obtain ⟨z,d,w⟩ := radius_small h.order h.base h.big h.fail
  refine ⟨fun e => ?_,d i hi,fun a x y => ?_⟩
  · subst i; omega
  have := h.live i hi a x
  have := (w i a hi x y).1
  omega

theorem size : p+4 ≤ ∑ z,C z := by
  by_contra! small
  have pos (z : V) (e : G.Adj z r) : 0 < C z := by
    by_contra! low
    have room := empty_budget h.order h.big {z,r}
      (by simp [h.zero,Nat.eq_zero_of_le_zero low])
    simp [e.ne] at room
    omega
  have room := empty_budget h.order h.big {r} (by simpa using h.zero)
  rw [card_singleton] at room
  have := h.order
  obtain ⟨i,j,hi,hj,pairs⟩ := pair_units (C := C) (by omega)
  obtain ⟨a,_,_,_,_,_,_,_,many⟩ := h.fork i (h.deep hi)
  obtain ⟨_,b,c,_,bc,_,wb,wc,_⟩ := h.fork j (h.deep hj)
  have other : ∃ w, a ≠ w ∧ LongWay G r j w := by
    by_cases eq : a = b
    · exact ⟨c,eq ▸ bc,wc⟩
    exact ⟨b,eq,wb⟩
  obtain ⟨w,ne,y,v,z⟩ := other
  obtain ⟨x,d,u,s⟩ := many y
  exact h.fail (deep_double pairs (h.deep hi) (h.deep hj) d ne
    (h.live i hi x u) (h.live j hj y v) (pos a s.2.1) (pos w z.2.1) u v s z)

end DeepFailure
end Pebbling
#print axioms Pebbling.DeepFailure.size
