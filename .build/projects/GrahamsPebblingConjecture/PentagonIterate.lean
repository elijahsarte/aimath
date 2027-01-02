import PentagonClosed

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

structure PentagonReady (G : SimpleGraph V) (r : V) (p : ℕ) : Prop where
  base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r
  two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2)
  large : 2 ≤ p
  slack : 16 * Fintype.card V ≤ 15 * p

theorem pentagon_enter (f : Row.Frame H t)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (large : 2 ≤ p) :
    PentagonReady (G □ H) (r,t) (5*p+max (p/2) ((6*p+12*Fintype.card V)/35)) := by
  obtain ⟨ordinary,odd⟩ := pentagon_closed f base two large
  refine ⟨ordinary,odd,by omega,?_⟩
  have h : Fintype.card I ≤ 5 := by
    have sub : (univ : Finset I) ⊆ {t,f.a,f.i,f.j,f.b} := by
      intro x _
      simpa only [mem_insert,mem_singleton] using f.cover x
    have a := card_le_card sub
    rw [card_univ] at a
    exact a.trans (by
      apply (card_insert_le ..).trans
      apply Nat.succ_le_succ
      apply (card_insert_le ..).trans
      apply Nat.succ_le_succ
      apply (card_insert_le ..).trans
      apply Nat.succ_le_succ
      apply (card_insert_le ..).trans
      simp)
  rw [Fintype.card_prod]
  have := Nat.mul_le_mul (order_le_rooted_sufficient r base) h
  omega

theorem PentagonReady.step (h : PentagonReady G r p) (f : Row.Frame H t) :
    PentagonReady (G □ H) (r,t) (11*p/2) := by
  have slack := h.slack
  have eq : 11*p/2 = 5*p+max (p/2) ((6*p+12*Fintype.card V)/35) := by omega
  rw [eq]
  exact pentagon_enter f h.base h.two h.large

end Pebbling
#print axioms Pebbling.PentagonReady.step
