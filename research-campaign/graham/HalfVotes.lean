import Mathlib.Data.Nat.Basic

/- OpenAI Codex. The borderline second vote and single-exit prices. -/
namespace Pebbling.HalfVotes

theorem split (H W L M : ℕ) (many : 2*H+4 ≤ W)
    (first : W < 2*L) (second : W ≤ 2*M) :
    H+3 ≤ L ∧ W < L+M ∧ (H+3 ≤ M ∨ W=2*H+4) := by omega

theorem no_deficit (W H d m R b J : ℕ)
    (tight : W=2*H+4) (sum : d+2*H+4 ≤ W)
    (account : 2*R+d+2*b=2*m+2+J) : d=0 ∧ m+1 ≤ R+b := by omega

theorem single (h E H a s : ℕ) (fold : 5+E+a ≤ h)
    (many : H+2 ≤ E) (discount : H=0 → s=1) :
    (a=0 ∧ 10 ≤ h+2+s) ∨ (a=1 ∧ 10 ≤ h+2) ∨
    (2 ≤ a ∧ 12 ≤ h+2+s) := by
  by_cases z : H=0
  · have := discount z
    omega
  omega

#print axioms split
#print axioms no_deficit
#print axioms single
end Pebbling.HalfVotes
