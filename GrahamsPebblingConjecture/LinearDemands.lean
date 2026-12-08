import PacketRouting
import Reduction

/-! Remove one full-distance stack and reserve its contribution to the
root. This extends a finite bounded-pile check to every demand. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem linear_demands_from_bounded {G : SimpleGraph V} {r : V} (cost offset : ℕ)
    (full : ∀ x, Produces G (pile x cost) (pile r 1))
    (bounded : ∀ (t : ℕ) (C : Config V), (∀ v, C v < cost) →
      cost * t + offset ≤ ∑ v, C v → Produces G C (pile r t)) :
    ∀ (t : ℕ) (C : Config V), cost * t + offset ≤ ∑ v, C v → Produces G C (pile r t) := by
  intro t
  induction t with
  | zero =>
      intro C _
      exact Produces.of_le (fun v => by simp [pile])
  | succ n ih =>
      intro C mass
      by_cases small : ∀ v, C v < cost
      · exact bounded (n + 1) C small mass
      push Not at small
      obtain ⟨x, available⟩ := small
      let rest := Function.update C x (C x - cost)
      have split : rest + pile x cost = C := by
        ext v
        by_cases h : v = x
        · subst v
          simp [rest, pile, Nat.sub_add_cancel available]
        · simp [rest, pile, h]
      have total : (∑ v, rest v) + cost = ∑ v, C v := by
        calc
          _ = ∑ v, (rest + pile x cost) v := by simp [sum_add_distrib, pile]
          _ = _ := by rw [split]
      have restMass : cost * n + offset ≤ ∑ v, rest v := by
        rw [Nat.mul_succ] at mass
        omega
      have result : pile r n + pile r 1 = pile r (n + 1) := by
        ext v
        by_cases h : v = r <;> simp [pile, h]
      simpa only [split, result] using (ih rest restMass).add (full x)

theorem linear_root_credit {G : SimpleGraph V} {r : V} {cost offset t : ℕ} (C : Config V)
    (positive : 1 ≤ cost)
    (linear : ∀ (d : ℕ) (D : Config V), cost * d + offset ≤ ∑ v, D v → Produces G D (pile r d))
    (enough : cost * t + offset ≤ (∑ v, C v) + (cost - 1) * C r) :
    Produces G C (pile r t) := by
  by_cases h : t ≤ C r
  · apply Produces.of_le
    intro v
    by_cases hv : v = r <;> simp [pile, hv, h]
  let rest := Function.update C r 0
  have split : rest + pile r (C r) = C := by
    ext v
    by_cases hv : v = r <;> simp [rest, pile, hv]
  have total : (∑ v, rest v) + C r = ∑ v, C v := by
    calc
      _ = ∑ v, (rest + pile r (C r)) v := by simp [sum_add_distrib, pile]
      _ = _ := by rw [split]
  have mass : cost * (t - C r) + offset ≤ ∑ v, rest v := by
    have budget : C r ≤ cost * C r := by simpa using Nat.mul_le_mul_right (C r) positive
    have ordered : cost * C r ≤ cost * t := Nat.mul_le_mul_left cost (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [← total, Nat.mul_sub_right_distrib, one_mul] at enough
    rw [Nat.mul_sub_left_distrib]
    omega
  have target : pile r (t - C r) + pile r (C r) = pile r t := by
    ext v
    by_cases hv : v = r
    · simp [pile, hv, Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    · simp [pile, hv]
  simpa only [split, target] using (linear (t - C r) rest mass).add
    (Produces.of_le (G := G) (le_refl (pile r (C r))))

omit [Fintype V] in
/-- Resolve demands independently in the first-factor fibers, then use the
resulting stock along the second factor. -/
theorem independent_fiber_packet_delivery {I : Type*} [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {x : V} {t : I}
    (C : Config (V × I)) (credit : Config I) (goal : ℕ)
    (rows : ∀ i, Produces G (fun v => C (v, i)) (pile x (credit i)))
    (finish : Produces H credit (pile t goal)) : Produces (G □ H) C (pile (x, t) goal) := by
  let column : H →g (G □ H) := (SimpleGraph.boxProdRight G H x).toHom
  have start : (∑ i, layer i (fun v => C (v, i))) = C := by
    ext ⟨v, i⟩
    simp [layer, Finset.sum_apply]
  have collected : (∑ i, layer i (pile x (credit i))) = pushConfig column credit := by
    ext ⟨v, i⟩
    by_cases hv : v = x
    · simp [layer, pushConfig, Finset.sum_apply, column, pile, hv]
    · simp [layer, pushConfig, Finset.sum_apply, column, pile, hv]
  have arrives : pushConfig column (pile t goal) = pile (x, t) goal := by
    ext ⟨v, i⟩
    by_cases hv : v = x
    · simp [pushConfig, Finset.sum_apply, column, pile, hv, eq_comm]
    · simp [pushConfig, Finset.sum_apply, column, pile, hv]
  have joined := Produces.sum univ _ _ (fun i _ => (rows i).layer H i)
  rw [start, collected] at joined
  have endgame := finish.map column
  rw [arrives] at endgame
  exact joined.trans endgame

omit [Fintype V] in
theorem independent_fiber_delivery {I : Type*} [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {x : V} {t : I}
    (C : Config (V × I)) (credit : Config I)
    (rows : ∀ i, Produces G (fun v => C (v, i)) (pile x (credit i)))
    (finish : Solvable H credit t) : Solvable (G □ H) C (x, t) :=
  independent_fiber_packet_delivery C credit 1 rows finish

omit [Fintype V] in
theorem fiber_projection_walk_solves {I : Type*} [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {x r : V} {t : I}
    (C : Config (V × I)) (credit : Config I) (finish : G.Walk x r)
    (rows : ∀ i, Produces G (fun v => C (v, i)) (pile x (credit i)))
    (delivery : Produces H credit (pile t (2 ^ finish.length))) : Solvable (G □ H) C (r, t) := by
  have projected := independent_fiber_packet_delivery C credit _ rows delivery
  let lifted := finish.map (G.boxProdLeft H t).toHom
  exact projected.trans (by simpa [lifted] using packets_along_walk lifted 1)

end Pebbling
