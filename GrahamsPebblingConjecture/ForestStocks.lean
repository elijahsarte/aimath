import PacketRouting

/-! Stock and packet bounds for a sweep toward an occupied core. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem unsolved_stock_below_walk_price {G : SimpleGraph V} {C : Config V} {u r : V}
    (path : G.Walk u r) (unsolved : ¬ Solvable G C r) : C u < 2 ^ path.length := by
  by_contra! enough
  apply unsolved
  have funded : pile u (2 ^ path.length) ≤ C := by
    intro v
    by_cases h : v = u
    · simpa [pile, h] using enough
    · simp [pile, h]
  exact (Produces.of_le funded).trans (by simpa using packets_along_walk path 1)

theorem sweep_send_at_most_excess (base extra incoming : ℕ) (small : base ≤ 1) :
    (base + extra + incoming) / 2 ≤ extra + incoming := by
  omega

theorem sweep_stock_cap (base stock incoming sent cap : ℕ)
    (swept : sent = (stock + incoming) / 2) (bound : stock ≤ cap) :
    stock - base ≤ min cap (2 * sent + 1 - incoming) - base := by
  apply Nat.sub_le_sub_right
  apply le_min bound
  omega

end Pebbling
