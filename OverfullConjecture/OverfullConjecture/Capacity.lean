module

public import OverfullConjecture.Basic

public section

namespace OverfullConjecture

/-- A matching with two distinct endpoints per edge uses at least twice as many vertices. -/
theorem matching_capacity (m s : ℕ) (h : 2 * m ≤ s) : m ≤ s / 2 := by
  omega

/-- An injection of edge-endpoint pairs into the vertex set certifies the matching bound. -/
theorem matching_capacity_of_injection {m s : ℕ}
    (f : Fin m × Fin 2 → Fin s) (hf : Function.Injective f) : m ≤ s / 2 := by
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Sum the capacity of each color class. -/
theorem sum_capacity {k s : ℕ} (counts : Fin k → ℕ)
    (h : ∀ i, counts i ≤ s / 2) : (∑ i, counts i) ≤ k * (s / 2) := by
  calc
    (∑ i, counts i) ≤ ∑ _i : Fin k, s / 2 := by
      exact Finset.sum_le_sum (fun i _ => h i)
    _ = k * (s / 2) := by simp

/-- Abstract packing certificate, not an assumption about every graph. -/
theorem capacity_obstruction {k s m : ℕ} (counts : Fin k → ℕ)
    (hcount : m = ∑ i, counts i) (h : ∀ i, counts i ≤ s / 2) :
    ¬ (k * (s / 2) < m) := by
  rw [hcount]
  exact Nat.not_lt.mpr (sum_capacity counts h)

/-- For odd order the excess criterion can be written using doubled edge count. -/
theorem odd_order_excess (s k m : ℕ) (hodd : s % 2 = 1) :
    k * (s / 2) < m ↔ k * (s - 1) < 2 * m := by
  have hs : s - 1 = 2 * (s / 2) := by omega
  have hm : k * (s - 1) = 2 * (k * (s / 2)) := by
    calc
      k * (s - 1) = k * (2 * (s / 2)) := congrArg (fun x => k * x) hs
      _ = 2 * (k * (s / 2)) := by ac_rfl
  rw [hm]
  omega

/-- Given the doubled-edge degree bound, an even-order set cannot be overfull. -/
theorem even_order_not_overfull (s k m : ℕ) (heven : s % 2 = 0)
    (hdegree : 2 * m ≤ k * s) : ¬ (k * (s / 2) < m) := by
  have hs : s = 2 * (s / 2) := by omega
  have hmul : k * s = 2 * (k * (s / 2)) := by
    calc
      k * s = k * (2 * (s / 2)) := congrArg (fun x => k * x) hs
      _ = 2 * (k * (s / 2)) := by ac_rfl
  rw [hmul] at hdegree
  omega

end OverfullConjecture
