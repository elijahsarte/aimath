import Std

namespace OverfullCuts

-- OpenAI Codex. Scalar form of the toggle boundary sum.
theorem toggle_center (k j crossing deficiency incident internal : Nat)
    (j2 : 2 ≤ j) (large : 6*j+5 ≤ k)
    (degree : deficiency ≤ 6+2*j)
    (count : incident ≤ crossing+internal)
    (two : internal ≤ 2)
    (toggles : 3*(crossing+1) ≤ deficiency+2*incident) :
    crossing ≤ 2*j+7 ∧ crossing < k := by
  omega

end OverfullCuts
#print axioms OverfullCuts.toggle_center
