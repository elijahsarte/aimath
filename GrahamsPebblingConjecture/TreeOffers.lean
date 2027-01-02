import PacketRouting

/-! Each offer records an endpoint, a full price, a saving and all
non-purchased stock consumed. The join rule requires equal endpoints. -/
namespace Pebbling
open SimpleGraph
variable {V : Type*} [DecidableEq V]

inductive TreeOffer (G : SimpleGraph V) (a : V) : V → ℕ → ℕ → Config V → Prop
  | buy {v : V} (p : G.Walk a v) : TreeOffer G a v (2 ^ p.length) 0 0
  | keep (v : V) (q : ℕ) : TreeOffer G a v q q (pile v 1)
  | join {v w : V} {q i j : ℕ} {C D : Config V} (edge : G.Adj v w)
      (left : TreeOffer G a v q i C) (right : TreeOffer G a v q j D) :
      TreeOffer G a w (2*q) (i+j) (C+D)

variable {G : SimpleGraph V} {a v : V} {q i : ℕ} {C : Config V}

theorem tree_offer_sound (offer : TreeOffer G a v q i C) :
    i ≤ q ∧ Produces G (pile a (q-i) + C) (pile v 1) := by
  induction offer with
  | buy p =>
    exact ⟨Nat.zero_le _, by simpa using packets_along_walk p 1⟩
  | keep x k =>
    refine ⟨le_rfl, Produces.of_le ?_⟩
    intro u
    simp [pile]
  | @join x y k s t A B edge _ _ one two =>
    have total : 2*k - (s+t) = (k-s) + (k-t) := by
      have := one.1
      have := two.1
      omega
    have split : pile a (2*k-(s+t)) + (A+B) =
        (pile a (k-s)+A) + (pile a (k-t)+B) := by
      ext u
      by_cases h : u = a <;> simp [pile, h, total]; omega
    have pair : pile x 1 + pile x 1 = pile x 2 := by
      ext u
      by_cases h : u = x <;> simp [pile, h]
    refine ⟨by omega, ?_⟩
    rw [split]
    have ready := one.2.add two.2
    rw [pair] at ready
    exact ready.trans (Produces.move edge)

theorem tree_offer_solves (offer : TreeOffer G a v q i C) (stock : Config V)
    (apart : C a = 0) (available : C ≤ stock) (budget : q ≤ stock a + i) :
    Solvable G stock v := by
  apply Produces.trans _ (tree_offer_sound offer).2
  apply Produces.of_le
  intro u
  by_cases hu : u = a
  · subst u
    simp [pile, apart]
    omega
  · simpa [pile, hu] using available u

end Pebbling
