import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Resource checks after the two-gateway separation. -/
namespace Pebbling.TwoHoles

/-- Use one pair at the initial gateway of the suffix. -/
theorem extra (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (big : 4 ≤ a ∨ 4 ≤ b) :
    2 ≤ (a-2)/2 + b/2 ∧ 2 ≤ a/2 + (b-2)/2 := by omega

/-- ha,hb,hx,hy indicate holes. distinct=1 for distinct a sources.
Zero occupied a sources requires at least 1+distinct source holes. -/
theorem vacancies (ha hb hx hy distinct : ℕ)
    (budget : ha+hb+hx+hy ≤ 2) (binary : ha≤1 ∧ hb≤1 ∧ hy≤1) :
    (ha=1 → 1+distinct≤hx → distinct=0 ∧ hb=0 ∧ hy=0) ∧
    (hb=1 → hy=1 → ha=0 ∧ hx=0) := by omega

/-- With a vacant, one token remains for the transfer at a after
the other resident token and the reverse relay supply two at x. -/
theorem reverse (x b a : ℕ) (source : 5 ≤ x) (relay : 2 ≤ b)
    (spare : 1 ≤ a) : 2 ≤ (x-2+b/2)/2 ∧ 1 ≤ (a+1)/2 := by omega

#print axioms extra
#print axioms vacancies
#print axioms reverse
end Pebbling.TwoHoles
