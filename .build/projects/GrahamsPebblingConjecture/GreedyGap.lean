import Pebbling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Pebbling
open Finset
variable {V : Type*} [DecidableEq V]

/-- Only edges strictly decreasing the given distance label may be used. -/
inductive DescendingStep (G : SimpleGraph V) (d : V → ℕ) : Config V → Config V → Prop
  | move (R : Config V) {u v : V} (edge : G.Adj u v) (drop : d v < d u) :
      DescendingStep G d (R + pile u 2) (R + pile v 1)

variable [Fintype V]

private theorem weighted_add (w : V → ℕ) (C : Config V) (v : V) (k : ℕ) :
    ∑ u, w u * (C + pile v k) u = (∑ u, w u * C u) + w v * k := by
  simp [Pi.add_apply, Nat.mul_add, sum_add_distrib, pile]

/-- A single initially stocked pebble outside a forward-closed region
cannot start a move there or be joined by a pebble from inside. -/
theorem descending_obstruction {G : SimpleGraph V} (d w : V → ℕ)
    (closed : ∀ u v, G.Adj u v → d v < d u → 0 < w u → 0 < w v ∧ w v ≤ 2*w u)
    {C : Config V} (outside : ∀ v, w v = 0 → C v ≤ 1)
    {r : V} (short : (∑ v, w v * C v) < w r) {D : Config V}
    (path : Relation.ReflTransGen (DescendingStep G d) C D) : D r = 0 := by
  have invariant : (∀ v, w v = 0 → D v ≤ 1) ∧ (∑ v, w v * D v) < w r := by
    induction path with
    | refl => exact ⟨outside, short⟩
    | tail _ step ih =>
      cases step with
      | @move R u v edge drop =>
        have active : 0 < w u := by
          by_contra! zero
          have bad := ih.1 u (Nat.eq_zero_of_le_zero zero)
          simp [pile] at bad
        obtain ⟨alive, bound⟩ := closed u v edge drop active
        constructor
        · intro x hx
          have ne : x ≠ v := by rintro rfl; omega
          have old := ih.1 x hx
          simp only [Pi.add_apply] at old
          simp [pile, ne]
          omega
        · have old := ih.2
          rw [weighted_add] at old ⊢
          omega
  by_contra! nonzero
  have lower := single_le_sum (f := fun v => w v * D v) (fun _ _ => Nat.zero_le _) (mem_univ r)
  have own := Nat.mul_le_mul_left (w r) (Nat.one_le_iff_ne_zero.mpr nonzero)
  have := invariant.2
  omega

end Pebbling
