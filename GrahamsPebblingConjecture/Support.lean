import Pebbling

/-! A legal routing certificate for occupied paths that meet at an empty
vertex. Paths can share their source if its pile supplies both moves. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The source contributes a spare pebble. The endpoint of the walk can be empty. -/
theorem walk_to_empty {G : SimpleGraph V} {x z : V} (p : G.Walk x z) :
    Produces G ((fun v => p.support.dropLast.count v) + pile x 1) (pile z 1) := by
  induction p with
  | @nil a =>
    apply Produces.of_le
    intro v
    simp
  | @cons a b c edge p ih =>
    have supply : (fun v => (Walk.cons edge p).support.dropLast.count v) =
        (fun v => p.support.dropLast.count v) + pile a 1 := by
      funext v
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]
      by_cases h : a = v <;> simp [pile, h, Ne.symm]
    have two : pile a 1 + pile a 1 = pile a 2 := by
      ext v
      by_cases h : v = a <;> simp [pile, h]
    rw [supply, add_assoc, two]
    exact ((Produces.of_le (le_refl (fun v => p.support.dropLast.count v))).add
      (Produces.move edge)).trans ih

/-- A pair starts an occupied simple path and delivers one pebble at its endpoint. -/
theorem occupied_walk_solves {G : SimpleGraph V} {C : Config V} {x z : V}
    (p : G.Walk x z) (hp : p.IsPath) (spare : 2 ≤ C x)
    (occupied : ∀ v ∈ p.support.dropLast, 1 ≤ C v) : Solvable G C z := by
  apply Produces.trans _ (walk_to_empty p)
  apply Produces.of_le
  intro v
  have count : p.support.dropLast.count v ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hp.support_nodup.sublist (List.dropLast_sublist _)) v
  by_cases hv : v = x
  · subst v
    simp only [Pi.add_apply, pile, ite_true]
    omega
  · simp only [Pi.add_apply, pile, hv, ite_false, Nat.add_zero]
    by_cases h : 0 < p.support.dropLast.count v
    · exact count.trans (occupied v (List.count_pos_iff.mp h))
    · omega

/-- Each path deposits one pebble at the common endpoint. Their initial stocks
are disjoint except that a shared source may supply four pebbles. -/
theorem two_paths_cross_hole {G : SimpleGraph V} {C : Config V} {x y z r : V}
    (p : G.Walk x z) (q : G.Walk y z) (hp : p.IsPath) (hq : q.IsPath)
    (share : ∀ v ∈ p.support.dropLast, v ∈ q.support.dropLast → v = x ∧ x = y)
    (occupied : ∀ v, v ∈ p.support.dropLast ∨ v ∈ q.support.dropLast → 1 ≤ C v)
    (hx : 2 ≤ C x) (hy : 2 ≤ C y) (same : x = y → 4 ≤ C x)
    (finish : G.Adj z r) : Solvable G C r := by
  have join : pile z 1 + pile z 1 = pile z 2 := by
    ext v
    by_cases hv : v = z <;> simp [pile, hv]
  have route := (walk_to_empty p).add (walk_to_empty q)
  rw [join] at route
  apply Produces.trans _ (route.trans (Produces.move finish))
  apply Produces.of_le
  intro v
  let b := p.support.dropLast.count v
  let c := q.support.dropLast.count v
  have hb : b ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hp.support_nodup.sublist (List.dropLast_sublist _)) v
  have hc : c ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hq.support_nodup.sublist (List.dropLast_sublist _)) v
  have both (first : 0 < b) (second : 0 < c) : v = x ∧ x = y :=
    share v (List.count_pos_iff.mp first) (List.count_pos_iff.mp second)
  have used (h : 0 < b + c) : 1 ≤ C v := by
    by_cases first : 0 < b
    · exact occupied v (Or.inl (List.count_pos_iff.mp first))
    · exact occupied v (Or.inr (List.count_pos_iff.mp (show 0 < c by omega)))
  change b + pile x 1 v + (c + pile y 1 v) ≤ C v
  by_cases hvx : v = x <;> by_cases hvy : v = y
  · have h : 4 ≤ C v := hvx ▸ same (hvx.symm.trans hvy)
    rw [show pile x 1 v = 1 from ite_eq_left hvx, show pile y 1 v = 1 from ite_eq_left hvy]
    omega
  · have bound : b + c ≤ 1 := by
      by_contra! larger
      exact hvy (hvx.trans (both (by omega) (by omega)).2)
    have h : 2 ≤ C v := hvx ▸ hx
    rw [show pile x 1 v = 1 from ite_eq_left hvx, show pile y 1 v = 0 from ite_eq_right hvy]
    omega
  · have bound : b + c ≤ 1 := by
      by_contra! larger
      exact hvx (both (by omega) (by omega)).1
    have h : 2 ≤ C v := hvy ▸ hy
    rw [show pile x 1 v = 0 from ite_eq_right hvx, show pile y 1 v = 1 from ite_eq_left hvy]
    omega
  · have bound : b + c ≤ 1 := by
      by_contra! larger
      exact hvx (both (by omega) (by omega)).1
    simp only [pile, hvx, hvy, ite_false]
    omega

/-- Four pebbles can cross one empty neighbor and start an occupied route. -/
theorem stack_crosses_hole {G : SimpleGraph V} {C : Config V} {x z a r : V}
    (first : G.Adj x z) (second : G.Adj z a) (p : G.Walk a r) (hp : p.IsPath)
    (stack : 4 ≤ C x) (separate : x ∉ p.support.dropLast)
    (occupied : ∀ v ∈ p.support.dropLast, 1 ≤ C v) : Solvable G C r := by
  let stock : Config V := fun v => p.support.dropLast.count v
  have transfers := (Produces.pairs first 2).trans (Produces.move second)
  apply Produces.trans _ (((Produces.of_le (le_refl stock)).add transfers).trans (walk_to_empty p))
  apply Produces.of_le
  intro v
  have count : stock v ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hp.support_nodup.sublist (List.dropLast_sublist _)) v
  by_cases hv : v = x
  · subst v
    have zero : stock x = 0 := List.count_eq_zero_of_not_mem separate
    simpa only [Pi.add_apply, pile, ite_true, zero, Nat.zero_add] using stack
  · simp only [Pi.add_apply, pile, hv, ite_false, Nat.add_zero]
    by_cases h : 0 < stock v
    · exact count.trans (occupied v (List.count_pos_iff.mp h))
    · omega

end Pebbling
