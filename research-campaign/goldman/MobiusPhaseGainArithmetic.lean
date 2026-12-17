import Init.Grind

namespace GoodmanResearch

private def phaseFallingProduct (n : Nat) : Nat → Nat
  | 0 => 1
  | count + 1 => phaseFallingProduct n count * (n - count)

/-- The first-row comparison with denominators and factorial factors cleared. -/
def PhaseWeightComparison (p s : Nat) : Prop :=
  3 * 2 ^ s * phaseFallingProduct p s * (2 * p + 1 + s * (2 * p - s)) ≤
    (p + 1) * phaseFallingProduct (2 * p) s * (2 * p + 1)

private instance (p s : Nat) : Decidable (PhaseWeightComparison p s) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- OpenAI Codex. All 45 integer-cleared comparisons for the first row
at caps six through eleven. -/
theorem phaseGainSmallCaps :
    ∀ (p : Fin 6) (s : Fin (p.val + 5)), PhaseWeightComparison (p.val + 6) (s.val + 1) := by
  decide

/-- OpenAI Codex. The quadratic bound in the first-row phase comparison
at a cap of at least twelve. -/
theorem phaseGainLargeCaps (p s : Int) (hp : 12 ≤ p) :
    0 ≤ (p + 1) * s ^ 2 - (13 * p + 1) * s + 4 * p * (p - 2) := by
  let t := p - 12
  have ht : 0 ≤ t := by omega
  have hp' : p = t + 12 := by omega
  have hs : 0 ≤ (2 * (t + 13) * s - (13 * t + 157)) ^ 2 :=
    Int.sq_nonneg _
  have hid :
      4 * (t + 13) * ((t + 13) * s ^ 2 - (13 * t + 157) * s + 4 * (t + 12) * (t + 10)) =
        (2 * (t + 13) * s - (13 * t + 157)) ^ 2 + 311 + 2414 * t + 391 * t ^ 2 + 16 * t ^ 3 := by
    grind
  have hn :
      0 ≤ 4 * (t + 13) * ((t + 13) * s ^ 2 - (13 * t + 157) * s + 4 * (t + 12) * (t + 10)) := by
    rw [hid]
    have h1 : 0 ≤ 2414 * t := Int.mul_nonneg (by decide) ht
    have h2 : 0 ≤ 391 * t ^ 2 := Int.mul_nonneg (by decide) (Int.pow_nonneg ht)
    have h3 : 0 ≤ 16 * t ^ 3 := Int.mul_nonneg (by decide) (Int.pow_nonneg ht)
    omega
  have h := Int.nonneg_of_mul_nonneg_right hn (by omega)
  rw [hp']
  grind

#print axioms phaseGainSmallCaps
#print axioms phaseGainLargeCaps

end GoodmanResearch
