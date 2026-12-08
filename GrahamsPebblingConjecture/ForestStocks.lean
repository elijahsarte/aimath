import PacketRouting
import LemkeReplay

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

/-- A reserve already at the receiving end reduces what must cross an edge. -/
theorem packets_with_receiver_reserve {G : SimpleGraph V} {u v : V} (edge : G.Adj u v)
    (need reserve : ℕ) (avail : reserve ≤ need) :
    Produces G (pile u (2 * (need - reserve)) + pile v reserve) (pile v need) := by
  have arrived : pile v (need - reserve) + pile v reserve = pile v need := by
    ext w
    by_cases h : w = v <;> simp [pile, h, Nat.sub_add_cancel avail]
  rw [← arrived]
  exact (Produces.pairs edge _).add (Produces.of_le (le_refl (pile v reserve)))

theorem shared_stock_paths_cross_hole {G : SimpleGraph V} {C : Config V} {x y z r : V}
    (p : G.Walk x z) (q : G.Walk y z) (hp : p.IsPath) (hq : q.IsPath)
    (shared : ∀ v ∈ p.support.dropLast, v ∈ q.support.dropLast → 4 ≤ C v)
    (occupied : ∀ v, v ∈ p.support.dropLast ∨ v ∈ q.support.dropLast → 1 ≤ C v)
    (hx : 2 ≤ C x) (hy : 2 ≤ C y) (same : x = y → 4 ≤ C x)
    (finish : G.Adj z r) : Solvable G C r := by
  have join : pile z 1 + pile z 1 = pile z 2 := by
    ext v
    by_cases h : v = z <;> simp [pile, h]
  have routes := (walk_to_empty p).add (walk_to_empty q)
  rw [join] at routes
  apply Produces.trans _ (routes.trans (Produces.move finish))
  apply Produces.of_le
  intro v
  let b := p.support.dropLast.count v
  let c := q.support.dropLast.count v
  have hb : b ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hp.support_nodup.sublist (List.dropLast_sublist _)) v
  have hc : c ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hq.support_nodup.sublist (List.dropLast_sublist _)) v
  have used (h : 0 < b + c) : 1 ≤ C v := by
    by_cases hfirst : 0 < b
    · exact occupied v (Or.inl (List.count_pos_iff.mp hfirst))
    · exact occupied v (Or.inr (List.count_pos_iff.mp (show 0 < c by omega)))
  have large (h : 1 < b + c) : 4 ≤ C v :=
    shared v (List.count_pos_iff.mp (show 0 < b by omega))
      (List.count_pos_iff.mp (show 0 < c by omega))
  change b + pile x 1 v + (c + pile y 1 v) ≤ C v
  by_cases hvx : v = x <;> by_cases hvy : v = y
  · have given : 4 ≤ C v := hvx ▸ same (hvx.symm.trans hvy)
    rw [show pile x 1 v = 1 from ite_eq_left hvx, show pile y 1 v = 1 from ite_eq_left hvy]
    omega
  · have given : 2 ≤ C v := hvx ▸ hx
    rw [show pile x 1 v = 1 from ite_eq_left hvx, show pile y 1 v = 0 from ite_eq_right hvy]
    by_cases h : 1 < b + c
    · have := large h
      omega
    · omega
  · have given : 2 ≤ C v := hvy ▸ hy
    rw [show pile x 1 v = 0 from ite_eq_right hvx, show pile y 1 v = 1 from ite_eq_left hvy]
    by_cases h : 1 < b + c
    · have := large h
      omega
    · omega
  · simp only [pile, hvx, hvy, ite_false]
    by_cases h : 1 < b + c
    · have := large h
      omega
    · by_cases nonzero : 0 < b + c
      · have := used nonzero
        omega
      · omega

theorem support44_forest_route : lemkePlanAccepts 2
    [(0, 1), (4, 1), (8, 1), (12, 1), (14, 2), (16, 9), (17, 1), (18, 1),
     (19, 1), (20, 3), (21, 1), (22, 3), (23, 1), (24, 1), (25, 1), (27, 1),
     (28, 5), (29, 1), (30, 2), (31, 1), (32, 1), (33, 1), (35, 1), (36, 1),
     (37, 1), (38, 1), (39, 1), (40, 3), (41, 1), (43, 1), (44, 1), (45, 1),
     (46, 1), (47, 1), (48, 1), (52, 1), (54, 1), (56, 1), (57, 1), (59, 1),
     (60, 1), (61, 1), (62, 1), (63, 1)]
    [(20, 28, 1), (22, 62, 1), (28, 29, 1), (28, 30, 2), (29, 26, 1), (30, 27, 1), (30, 38, 1), (38, 46, 1), (46, 45, 1), (62, 61, 1), (27, 26, 1), (45, 53, 1), (61, 53, 1), (26, 50, 1), (53, 50, 1), (50, 2, 1)] = true := by decide

end Pebbling
