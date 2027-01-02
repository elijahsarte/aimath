import Init.Data.Nat.Lemmas

namespace GoodmanResearch

/-- OpenAI Codex. Integer-cleared monotonicity step for the denominator
transfer ratio when the denominator degree is below twice the valence cap. -/
theorem denominatorTransferRatioStep (p s k n : Nat) (hs : 1 ≤ s)
    (hn : p < n) (hk : 1 ≤ k) :
    (n + p - s) * (n + k + 1) ≤ (n + p + 1) * (n + k) := by
  have hsmall : n + p - s ≤ 2 * (n + k) := by omega
  have hlarge : n + p - s + 2 ≤ n + p + 1 := by omega
  calc
    (n + p - s) * (n + k + 1) = (n + p - s) * (n + k) + (n + p - s) :=
      Nat.mul_succ _ _
    _ ≤ (n + p - s) * (n + k) + 2 * (n + k) :=
      Nat.add_le_add_left hsmall _
    _ = (n + p - s + 2) * (n + k) :=
      (Nat.add_mul _ _ _).symm
    _ ≤ (n + p + 1) * (n + k) :=
      Nat.mul_le_mul_right _ hlarge

/-- The product of the first count terms of the descending sequence from n. -/
def fallingProduct (n : Nat) : Nat → Nat
  | 0 => 1
  | count + 1 => fallingProduct n count * (n - count)

/-- OpenAI Codex. The integer product inequality used to bound the degree
condition by a power of two. -/
theorem twiceFallingProduct (p count : Nat) :
    2 ^ count * fallingProduct p count ≤ fallingProduct (2 * p) count := by
  induction count with
  | zero => simp [fallingProduct]
  | succ count ih =>
      simp only [Nat.pow_succ, fallingProduct]
      calc
        2 ^ count * 2 * (fallingProduct p count * (p - count)) =
            (2 ^ count * fallingProduct p count) * (2 * (p - count)) := by ac_rfl
        _ ≤ fallingProduct (2 * p) count * (2 * p - count) :=
          Nat.mul_le_mul ih (by omega)

#print axioms denominatorTransferRatioStep
#print axioms twiceFallingProduct

end GoodmanResearch
