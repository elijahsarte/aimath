import Init

/- OpenAI Codex. Scalar implications for regular completion on even shores. -/
namespace Overfull.EvenTight

theorem matching (n E g : Nat) (size : 22 ≤ n) (few : g ≤ 2)
    (excess : E ≤ g) : 14 + g + 3*E ≤ n := by omega

theorem unmarked (g t u : Nat) (many : 3 ≤ g)
    (total : t + u ≤ g + 2) : t < g ∨ u < g := by omega

theorem paired (r t u D T : Nat) (many : 3 ≤ r)
    (total : t+u ≤ 4) (d : D ≤ 1) (e : T ≤ 1)
    (other : T = 1 → u = 1) :
    t+T < r ∨ u+D < r := by omega

theorem insertion (r t D l missing : Nat)
    (lower : r+l ≤ missing+D) (upper : missing ≤ l+t) :
    r ≤ t+D := by omega

theorem load (h r b : Nat) (even : (h+r)%2 = 0)
    (bound : h+2 ≤ 2*b+r) (used : 2*b ≤ h+2) :
    h+2-2*b ≤ r ∧ (r-(h+2-2*b))%2 = 0 := by omega

#print axioms matching
#print axioms unmarked
#print axioms paired
#print axioms insertion
#print axioms load
end Overfull.EvenTight
