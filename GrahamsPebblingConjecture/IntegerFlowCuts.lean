import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic

/-! A finite integral flow certifies all minimum cuts through its residual arcs. -/

namespace Pebbling

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

def netFlow (flow : V → V → ℤ) (v : V) : ℤ :=
  (∑ u, flow v u) - ∑ u, flow u v

theorem flow_cut_identity (flow : V → V → ℤ) (side : Finset V) :
    (∑ v ∈ side, netFlow flow v) =
      (∑ v ∈ side, ∑ u ∈ sideᶜ, flow v u) - ∑ v ∈ side, ∑ u ∈ sideᶜ, flow u v := by
  have outgoing :
      (∑ v ∈ side, ∑ u, flow v u) =
        (∑ v ∈ side, ∑ u ∈ side, flow v u) + ∑ v ∈ side, ∑ u ∈ sideᶜ, flow v u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => (sum_add_sum_compl side (flow v)).symm)
  have incoming :
      (∑ v ∈ side, ∑ u, flow u v) =
        (∑ v ∈ side, ∑ u ∈ side, flow u v) + ∑ v ∈ side, ∑ u ∈ sideᶜ, flow u v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => (sum_add_sum_compl side (fun u => flow u v)).symm)
  have internal :
      (∑ v ∈ side, ∑ u ∈ side, flow v u) = ∑ v ∈ side, ∑ u ∈ side, flow u v := sum_comm
  simp only [netFlow, sum_sub_distrib]
  rw [outgoing, incoming, internal]
  omega

theorem residual_cut_certificate (flow cap : V → V → ℤ) (side : Finset V)
    (nonnegative : ∀ u v, 0 ≤ flow u v)
    (feasible : ∀ u v, flow u v ≤ cap u v) :
    (∑ v ∈ side, netFlow flow v) ≤ ∑ v ∈ side, ∑ u ∈ sideᶜ, cap v u := by
  rw [flow_cut_identity, ← sum_sub_distrib]
  exact sum_le_sum (fun v _ => by
    rw [← sum_sub_distrib]
    exact sum_le_sum (fun u _ => by
      have forward := feasible v u
      have backward := nonnegative u v
      omega))

theorem residual_cut_saturation (flow cap : V → V → ℤ) (side : Finset V)
    (nonnegative : ∀ u v, 0 ≤ flow u v)
    (feasible : ∀ u v, flow u v ≤ cap u v) :
    (∑ v ∈ side, netFlow flow v) = (∑ v ∈ side, ∑ u ∈ sideᶜ, cap v u) ↔
      ∀ v ∈ side, ∀ u ∈ sideᶜ, flow v u = cap v u ∧ flow u v = 0 := by
  let slack (v u : V) := cap v u - flow v u + flow u v
  have positive (v u : V) : 0 ≤ slack v u := by
    dsimp [slack]
    have first := feasible v u
    have next := nonnegative u v
    omega
  have decomposed :
      (∑ v ∈ side, ∑ u ∈ sideᶜ, slack v u) =
        (∑ v ∈ side, ∑ u ∈ sideᶜ, cap v u) - (∑ v ∈ side, netFlow flow v) := by
    rw [flow_cut_identity]
    simp only [slack, sum_add_distrib, sum_sub_distrib]
    omega
  constructor
  · intro eq v hv u hu
    have zero : (∑ v ∈ side, ∑ u ∈ sideᶜ, slack v u) = 0 := by
      rw [decomposed, eq, sub_self]
    have lower : slack v u ≤ ∑ v ∈ side, ∑ u ∈ sideᶜ, slack v u := by
      exact (single_le_sum (f := slack v) (fun a _ => positive v a) hu).trans
        (single_le_sum (fun b _ => sum_nonneg (fun a _ => positive b a)) hv)
    have first := feasible v u
    have next := nonnegative u v
    rw [zero] at lower
    dsimp [slack] at lower
    omega
  · intro all
    have zero : (∑ v ∈ side, ∑ u ∈ sideᶜ, slack v u) = 0 :=
      sum_eq_zero (fun v hv => sum_eq_zero (fun u hu => by
        obtain ⟨full, returned⟩ := all v hv u hu
        simp [slack, full, returned]))
    rw [decomposed] at zero
    omega

end Pebbling
