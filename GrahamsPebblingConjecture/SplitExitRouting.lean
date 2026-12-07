import Support

/-! At a degree-two exit, one occupied route supplies one packet and a
direct neighbor supplies two additional packets. -/

namespace Pebbling

open SimpleGraph

theorem split_exit_core_demand (p q : ℕ) (positiveP : 1 ≤ p) (positiveQ : 1 ≤ q)
    (short : p / 2 + q / 2 < 3) :
    (2 * ((4 - p) + (2 - q)) - 1 + (p - 1) + (q - 1) ≤ 7) ∨
    (2 * ((2 - p) + (4 - q)) - 1 + (p - 1) + (q - 1) ≤ 7) := by
  by_cases larger : q ≤ p
  · left
    omega
  · right
    omega

theorem split_exit_routes_four {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C : Config V}
    {p q u : V} (direct : G.Adj p u) (walk : G.Walk q u)
    (stock : (pile p 4 + ((fun v => walk.support.dropLast.count v) + pile q 1)) + pile u 1 ≤ C) :
    Produces G C (pile u 4) := by
  have four : (pile u 2 + pile u 1) + pile u 1 = pile u 4 := by
    ext v
    by_cases h : v = u <;> simp [pile, h]
  have routes := (Produces.pairs direct 2).add (walk_to_empty walk)
  rw [← four]
  exact (Produces.of_le stock).trans (routes.add (Produces.of_le (le_refl (pile u 1))))

end Pebbling
