import Init

/- OpenAI Codex. Fan arithmetic at n omissions and n-2 colors. -/
namespace Overfull.OneExtra

theorem high (k t s j : Nat) (large : 4 ≤ t)
    (holes : 2*(t+s)+(t-1)*j ≤ 2*(k+2)) (failed : k+2 ≤ t+s+j) :
    j = 0 ∧ t+s = k+2 := by
  have := Nat.mul_le_mul_right j (show 3 ≤ t-1 by omega)
  omega

theorem saturated (k t s j : Nat) (size : 11 ≤ k)
    (large : 4 ≤ t) (order : s ≤ t)
    (holes : 2*(t+s)+(t-1)*j ≤ 2*(k+2)) (failed : k+1 ≤ t+s+j) :
    j = 0 ∧ k+1 ≤ t+s ∧ 2*(k+2) < 2*(t+s)+(t-1) := by
  have := Nat.mul_le_mul_right j (show 3 ≤ t-1 by omega)
  by_cases h : 6 ≤ t
  · have hi := Nat.mul_le_mul_right j (show 5 ≤ t-1 by omega)
    omega
  · by_cases h' : 5 ≤ t
    · have mid := Nat.mul_le_mul_right j (show 4 ≤ t-1 by omega)
      omega
    · omega

theorem reserve (k t s x y : Nat) (total : t+s = k+2)
    (left : x+2 = t) (right : y+2 = s) : x+y+2 = k := by omega

theorem marked (k j : Nat) (size : 11 ≤ k) (count : 4*j+8 ≤ 2*(k+2)) :
    3 ≤ k-2-j := by omega

theorem choice (n h : Nat) (size : 13 ≤ n) (few : h ≤ 1)
    (covered : n ≤ 4*h+4) : False := by omega

#print axioms high
#print axioms saturated
#print axioms reserve
#print axioms marked
#print axioms choice
end Overfull.OneExtra
