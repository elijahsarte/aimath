import PacketRouting
import Reduction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent stock transfers into an embedded sufficient core, and
lifting a rooted weight inequality through such transfers. -/

namespace Pebbling

open Finset SimpleGraph

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]

theorem sufficient_core_packets {G : SimpleGraph V} {K : SimpleGraph W}
    (embed : K →g G) {r : W} {bound : ℕ} (hsuff : Sufficient K bound)
    (C : Config V) (dest : V → W) (route : ∀ v, G.Walk v (embed (dest v)))
    (mass : bound ≤ ∑ v, C v / 2 ^ (route v).length) : Solvable G C (embed r) := by
  let credits : Config W := ∑ v, pile (dest v) (C v / 2 ^ (route v).length)
  have creditMass : (∑ w, credits w) = ∑ v, C v / 2 ^ (route v).length := by
    simp only [credits, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [pile]
  have collected : walkPackets C (fun v => embed (dest v)) route = pushConfig embed credits := by
    simp only [walkPackets, credits, push_sum, push_pile]
  have transfer := independent_walks_produce C (fun v => embed (dest v)) route
  rw [collected] at transfer
  have finish : Produces K credits (pile r 1) := hsuff credits (creditMass.symm ▸ mass) r
  exact transfer.trans (by simpa only [push_pile] using finish.map embed)

omit [DecidableEq W] [Fintype W] in
theorem lift_weight_bound_through_packets {G : SimpleGraph V} {r : V} (weight : V → ℕ)
    {bound : ℕ} (necessary : ∀ D : Config V, ¬Solvable G D r → ∑ v, weight v * D v ≤ bound)
    (C : Config V) (dest : V → V) (route : ∀ v, G.Walk v (dest v))
    (unsolved : ¬Solvable G C r) :
    ∑ v, weight (dest v) * (C v / 2 ^ (route v).length) ≤ bound := by
  have still : ¬Solvable G (walkPackets C dest route) r :=
    fun reach => unsolved ((independent_walks_produce C dest route).trans reach)
  have score : (∑ u, weight u * walkPackets C dest route u) =
      ∑ v, weight (dest v) * (C v / 2 ^ (route v).length) := by
    simp only [walkPackets, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    simp [pile, mul_ite]
  rw [← score]
  exact necessary _ still

end Pebbling
