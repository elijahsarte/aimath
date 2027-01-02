import Init.Data.Nat.Lemmas

namespace GoodmanResearch

private abbrev unit : Nat := 1000000
private abbrev rootFiveLower : Nat := 2236067
private abbrev rootFiveUpper : Nat := 2236068
private abbrev rootSixLower : Nat := 2449489
private abbrev sinUpper : Nat := 951057
private abbrev cosLower : Nat := 309016
private abbrev cosUpper : Nat := 309017
private abbrev angleLowerNum : Nat := 2 * 3141592

/-- OpenAI Codex. Integer-cleared rational inputs to the bivalent sine comparison. -/
theorem mobiusSineComparisonConstants :
    rootFiveLower ^ 2 < 5 * unit ^ 2 ∧
    5 * unit ^ 2 < rootFiveUpper ^ 2 ∧
    rootSixLower ^ 2 < 6 * unit ^ 2 ∧
    (10 * unit + 2 * rootFiveUpper) * unit < 16 * sinUpper ^ 2 ∧
    4 * cosLower + unit < rootFiveLower ∧
    rootFiveUpper ≤ 4 * cosUpper + unit ∧
    5 * sinUpper * cosUpper < angleLowerNum * unit ∧
    20 * sinUpper * unit ^ 2 + 5 * rootSixLower * sinUpper * cosUpper <
      rootSixLower * angleLowerNum * unit + 4 * angleLowerNum * cosLower * unit ∧
    5 * sinUpper * unit < 4 * unit ^ 2 + rootSixLower * cosLower := by
  decide

/-- OpenAI Codex. Integer-cleared inputs to the bivalent phase-loss contradiction. -/
theorem mobiusPhaseComparisonConstants :
    201 + 32 ^ 2 = 35 ^ 2 ∧
    20 * 201 < 64 ^ 2 ∧
    22 ^ 2 < 10 * 7 ^ 2 ∧
    201 ^ 2 * 40 * 441 < 64 ^ 2 * 35 ^ 2 * (441 - 40) := by
  decide

#print axioms mobiusSineComparisonConstants
#print axioms mobiusPhaseComparisonConstants

end GoodmanResearch
