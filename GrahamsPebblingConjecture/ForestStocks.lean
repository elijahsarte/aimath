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

theorem transfer_preserves_occupied {G : SimpleGraph V} {C : Config V} {u v : V}
    (edge : G.Adj u v) (packets : ℕ) (stock : 2 * packets + 1 ≤ C u) :
    ∃ D, Produces G C D ∧ C v + packets ≤ D v ∧
      ∀ w, 1 ≤ C w → 1 ≤ D w := by
  let reserve : Config V := C - pile u (2 * packets)
  have separated : u ≠ v := G.ne_of_adj edge
  have split : reserve + pile u (2 * packets) = C := by
    ext w
    by_cases hw : w = u
    · subst w
      simp only [reserve, Pi.add_apply, Pi.sub_apply, pile, ite_true]
      omega
    · simp [reserve, pile, hw]
  refine ⟨reserve + pile v packets, ?_, ?_, ?_⟩
  · rw [← split]
    exact (Produces.of_le (le_refl reserve)).add (Produces.pairs edge packets)
  · simp [reserve, pile, Ne.symm separated]
  · intro w prior
    by_cases hw : w = u
    · subst w
      simp only [reserve, Pi.add_apply, Pi.sub_apply, pile, separated, ite_true, ite_false, add_zero]
      omega
    · simp only [reserve, Pi.add_apply, Pi.sub_apply, pile, hw, ite_false, Nat.sub_zero]
      omega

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

theorem layered_arrival_step {G : SimpleGraph V} (level : V → ℕ)
    {C primaryStock : Config V} {u v : V} (edge : G.Adj u v)
    (levelU : level u = level v + 1) (primaryLe : primaryStock ≤ C)
    (primaryLevel : ∀ w, primaryStock w ≠ 0 → w = u ∨ level u < level w)
    (peers : Finset V) (uOutside : u ∉ peers)
    (peerLevel : ∀ w ∈ peers, level w = level u)
    (peerEdge : ∀ w ∈ peers, G.Adj w v) (packets : ℕ)
    (primary : Produces G primaryStock (pile u (2 * packets))) :
    Produces G
      (primaryStock + (∑ w ∈ peers, pile w (2 * (C w / 2))) + pile v (C v))
      (pile v (packets + (∑ w ∈ peers, C w / 2) + C v)) ∧
    primaryStock + (∑ w ∈ peers, pile w (2 * (C w / 2))) + pile v (C v) ≤ C := by
  have peerStock (w : V) :
      (∑ s ∈ peers, pile s (2 * (C s / 2))) w =
        if w ∈ peers then 2 * (C w / 2) else 0 := by
    rw [Finset.sum_apply]
    by_cases hw : w ∈ peers
    · simp [hw, pile]
    · simp [pile, hw]
  constructor
  · have fromPeers := Produces.sum peers (fun w => pile w (2 * (C w / 2)))
        (fun w => pile v (C w / 2)) (fun w hw => Produces.pairs (peerEdge w hw) (C w / 2))
    have addPeaks : pile v packets + (∑ w ∈ peers, pile v (C w / 2)) + pile v (C v) =
        pile v (packets + (∑ w ∈ peers, C w / 2) + C v) := by
      ext w
      by_cases hw : w = v <;> simp [pile, hw, Finset.sum_apply]
    rw [← addPeaks]
    exact ((primary.trans (Produces.pairs edge packets)).add fromPeers).add
      (Produces.of_le (le_refl _))
  · intro w
    change primaryStock w + (∑ s ∈ peers, pile s (2 * (C s / 2))) w + pile v (C v) w ≤ C w
    rw [peerStock]
    by_cases hv : w = v
    · subst w
      have notPeer : v ∉ peers := fun h => by have := peerLevel v h; omega
      have absent : primaryStock v = 0 := by
        by_contra nonzero
        rcases primaryLevel v nonzero with eq | larger
        · simp [eq] at levelU
        · omega
      simp [notPeer, absent, pile]
    · by_cases listed : w ∈ peers
      · have absent : primaryStock w = 0 := by
          by_contra nonzero
          have same := peerLevel w listed
          rcases primaryLevel w nonzero with eq | larger
          · exact uOutside (eq ▸ listed)
          · omega
        simp only [listed, ite_true, absent, zero_add, pile, hv, ite_false, add_zero]
        omega
      · simpa [listed, pile, hv] using primaryLe w

theorem support13_antipodal_route : lemkePlanAccepts 9
    [(4, 1), (27, 1), (28, 2), (32, 1), (35, 2), (36, 47), (37, 2),
     (38, 2), (44, 2), (47, 1), (61, 1), (62, 1), (63, 1)]
    [(36, 35, 2), (36, 37, 2), (36, 38, 4), (36, 52, 14), (52, 4, 7),
     (38, 32, 3), (35, 51, 2), (37, 53, 2), (4, 3, 1), (51, 3, 1),
     (4, 5, 1), (53, 5, 1), (4, 6, 2), (32, 48, 2), (6, 0, 1),
     (48, 0, 1), (3, 2, 1), (5, 2, 1), (0, 1, 1), (2, 1, 1), (1, 9, 1)] = true := by
  decide

theorem support13_midpoint_tree_route : lemkePlanAccepts 9
    [(4, 2), (20, 2), (27, 2), (28, 4), (29, 2), (32, 2), (36, 25),
     (37, 4), (38, 7), (39, 3), (44, 3), (52, 4), (60, 4)]
    [(36, 28, 12), (52, 4, 2), (28, 20, 8), (60, 20, 2), (20, 12, 6),
     (4, 12, 2), (12, 13, 4), (13, 10, 2), (10, 9, 1)] = true := by
  decide

theorem adjacent_stock_one_exit (near far : ℕ) (occupied : 1 ≤ near)
    (insufficient : near + far / 2 < 4) : (near - 1) + (far - 1) ≤ 4 := by
  omega

def outsideStock (region : Finset V) (C : Config V) : Config V :=
  fun v => if v ∈ region then 0 else C v

theorem outsideStock_add_pile (region : Finset V) (C : Config V) {u : V}
    (outside : u ∉ region) (n : ℕ) :
    outsideStock region (C + pile u n) = outsideStock region C + pile u n := by
  ext x
  by_cases hx : x ∈ region
  · have ne : x ≠ u := fun h => outside (h ▸ hx)
    simp [outsideStock, hx, pile, ne]
  · simp [outsideStock, hx]

theorem moves_restrict_until_entry {G : SimpleGraph V} (region : Finset V)
    {C D : Config V} (singletons : ∀ v ∈ region, C v ≤ 1) (run : Moves G C D) :
    (∃ v ∈ region, Solvable G (outsideStock region C) v) ∨
      ((∀ v ∈ region, D v = C v) ∧ Moves G (outsideStock region C) (outsideStock region D)) := by
  induction run with
  | refl => exact Or.inr ⟨fun _ _ => rfl, .refl⟩
  | tail _ step ih =>
      rcases ih with landed | ⟨same, restricted⟩
      · exact Or.inl landed
      cases step with
      | @move R u v edge =>
          have outside : u ∉ region := by
            intro hu
            have prior := same u hu
            have stock := singletons u hu
            simp [pile] at prior
            omega
          rw [outsideStock_add_pile region R outside] at restricted
          have following := restricted.tail (Step.move (outsideStock region R) edge)
          by_cases inside : v ∈ region
          · exact Or.inl ⟨v, inside, outsideStock region R, by simpa [add_comm] using following⟩
          · apply Or.inr
            refine ⟨?_, ?_⟩
            · intro w hw
              have wu : w ≠ u := fun h => outside (h ▸ hw)
              have wv : w ≠ v := fun h => inside (h ▸ hw)
              simpa [pile, wu, wv] using same w hw
            · rw [outsideStock_add_pile region R inside]
              exact following

theorem first_entry_from_outside {G : SimpleGraph V} (region : Finset V)
    {C : Config V} {root : V} (atRoot : root ∈ region) (empty : C root = 0)
    (singletons : ∀ v ∈ region, C v ≤ 1) (solves : Solvable G C root) :
    ∃ v ∈ region, Solvable G (outsideStock region C) v := by
  obtain ⟨rest, run⟩ := solves
  rcases moves_restrict_until_entry region singletons run with entered | ⟨same, _⟩
  · exact entered
  · have impossible := same root atRoot
    simp [pile, empty] at impossible

theorem outside_entry_crosses_occupied_path {G : SimpleGraph V} (region : Finset V)
    {C : Config V} {entry root : V} (path : G.Walk entry root) (simple : path.IsPath)
    (kept : ∀ v ∈ path.support.dropLast, v ∈ region ∧ 1 ≤ C v)
    (delivered : Solvable G (outsideStock region C) entry) : Solvable G C root := by
  let reserve : Config V := fun v => path.support.dropLast.count v
  have available : outsideStock region C + reserve ≤ C := by
    intro v
    change outsideStock region C v + path.support.dropLast.count v ≤ C v
    have atMost := List.nodup_iff_count_le_one.mp
      (simple.support_nodup.sublist (List.dropLast_sublist _)) v
    by_cases h : v ∈ path.support.dropLast
    · obtain ⟨belongs, occupied⟩ := kept v h
      simpa [outsideStock, belongs] using atMost.trans occupied
    · have zero : path.support.dropLast.count v = 0 := by
        exact List.count_eq_zero.mpr h
      rw [zero, add_zero]
      by_cases belongs : v ∈ region <;> simp [outsideStock, belongs]
  have together := delivered.add (Produces.of_le (G := G) (le_refl reserve))
  exact (Produces.of_le available).trans
    (together.trans (by simpa [reserve, add_comm] using walk_to_empty path))

theorem solves_iff_first_entry {G : SimpleGraph V} (region : Finset V)
    {C : Config V} {root : V} (atRoot : root ∈ region) (empty : C root = 0)
    (singletons : ∀ v ∈ region, C v ≤ 1)
    (paths : ∀ v ∈ region, ∃ path : G.Walk v root, path.IsPath ∧
      ∀ u ∈ path.support.dropLast, u ∈ region ∧ 1 ≤ C u) :
    Solvable G C root ↔ ∃ v ∈ region, Solvable G (outsideStock region C) v := by
  refine ⟨first_entry_from_outside region atRoot empty singletons, ?_⟩
  rintro ⟨v, hv, delivered⟩
  obtain ⟨path, simple, kept⟩ := paths v hv
  exact outside_entry_crosses_occupied_path region path simple kept delivered

end Pebbling
