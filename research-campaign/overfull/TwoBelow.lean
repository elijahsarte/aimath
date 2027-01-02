import Init

/- OpenAI Codex. Failed fan budgets with two fewer colors than tips. -/
namespace Overfull.TwoBelow

theorem high (k f t s j : Nat) (budget : f ≤ k+1) (large : 4 ≤ t)
    (holes : 2*(t+s)+(t-1)*j ≤ 2*f) (failed : k+2 ≤ t+s+j) :
    False := by
  have := Nat.mul_le_mul_right j (show 3 ≤ t-1 by omega)
  omega

theorem saturated (k f t s j : Nat) (budget : f ≤ k+1) (large : 4 ≤ t)
    (holes : 2*(t+s)+(t-1)*j ≤ 2*f) (failed : k+1 ≤ t+s+j) :
    j = 0 ∧ t+s = f ∧ f=k+1 := by
  have := Nat.mul_le_mul_right j (show 3 ≤ t-1 by omega)
  omega

theorem low (r t l : Nat) (leaves : 1 ≤ l) (size : 2 ≤ r)
    (lowDegree : t ≤ 3) (safe : r ≥ 3 ∨ t ≤ 2) :
    l-1+(t-1) < r+1+(l-2) := by omega

theorem marked (k j f : Nat) (size : k ≥ 7)
    (budget : f ≤ k+1) (count : 4*j+8 ≤ 2*f) :
    3 ≤ k-2-j := by omega

theorem leafCount (n k f h e : Nat) (size : n=k+2)
    (budget : f ≤ k+1) (sum : 2*f+h=2*n+e) :
    2 ≤ h ∧ (h=2 → e=0) := by omega

#print axioms high
#print axioms saturated
#print axioms low
#print axioms marked
#print axioms leafCount
end Overfull.TwoBelow
