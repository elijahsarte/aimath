import Init

namespace Hadamard.RowCompression

def threshold : Nat := (2^22 * 662671875)^2 * 22 * (506*21)^21

def bound (T r E : Nat) : Nat :=
  let q := 23*T - r*r
  q * (506^2 - 22*E - q)^21

theorem energy_mono (T r E F : Nat) (h : E ≤ F) :
    bound T r F ≤ bound T r E := by
  unfold bound
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

-- For a positive row sum above one, r = 1 + 4*d with d positive.
theorem low_total (r E : Nat) (hr : 5 ≤ r) (hm : r % 4 = 1)
    (he : 30 ≤ E) : bound 87 r E ≤ threshold := by
  apply Nat.le_trans (energy_mono 87 r 30 E he)
  by_cases h : 45 ≤ r
  · have hz : 23*87 - r*r = 0 := by
      have := Nat.mul_le_mul h h
      omega
    simp [bound, hz]
  have cases : r = 5 ∨ r = 9 ∨ r = 13 ∨ r = 17 ∨ r = 21 ∨
      r = 25 ∨ r = 29 ∨ r = 33 ∨ r = 37 ∨ r = 41 := by omega
  rcases cases with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> subst r <;> decide

-- Each pair stores the signed row sum and off-diagonal square sum.
def total : List (Int × Nat) → Int
  | [] => 0
  | x :: xs => x.1 + total xs

theorem small_rows (xs : List (Int × Nat))
    (h : ∀ x ∈ xs, x.1 % 4 = 1 ∧ 2*x.1 + 20 ≤ (x.2 : Int) ∧
      threshold < bound 87 x.1.natAbs x.2) :
    total xs ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hm, he, hb⟩ := h x (by simp)
    have hx : x.1 ≤ 1 := by
      apply Classical.byContradiction; intro hn
      exact Nat.not_lt_of_ge (low_total x.1.natAbs x.2 (by omega)
        (by omega) (by omega)) hb
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

theorem improved_min (xs : List (Int × Nat)) (hn : xs.length = 23)
    (hmin : 87 ≤ total xs) (hm : total xs % 8 = 7)
    (h : ∀ x ∈ xs, x.1 % 4 = 1 ∧ 2*x.1 + 20 ≤ (x.2 : Int) ∧
      threshold < bound (total xs).toNat x.1.natAbs x.2) :
    95 ≤ total xs := by
  by_cases ht : total xs = 87
  · rw [ht] at h
    have := small_rows xs h
    omega
  omega

end Hadamard.RowCompression

namespace Hadamard.RowCompression

-- Cleared denominators after the log bound and exp(x) >= 1+x.
def shiftedTest (T m : Nat) : Prop :=
  (2^22 * 662671875)^2 * (T+529) * (46+2*m) < 24^23 * T * (46+m)

theorem shifted_min (s m : Nat) (hs : 8 ≤ s) (hm : s ≤ m)
    (h : shiftedTest (23+8*s) m) : 111 ≤ 23+8*s := by
  by_cases hi : 11 ≤ s
  · omega
  have cases : s = 8 ∨ s = 9 ∨ s = 10 := by omega
  rcases cases with h1|h1|h1 <;> subst s <;> unfold shiftedTest at h <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h <;> omega

end Hadamard.RowCompression
