import Init

/- OpenAI Codex. A failed fan forces a two-tip cover of the missing graph. -/
namespace Overfull.MinusOne

theorem center (r l t missing : Nat)
    (many : 2 ≤ r) (lower : r+l ≤ missing)
    (upper : missing+1 ≤ l+t) : 3 ≤ t := by omega

theorem firstLeaf (k t u j l missing : Nat)
    (lower : k+l ≤ missing+u+j+1)
    (upper : missing+1 ≤ l+t) : k ≤ t+u+j := by omega

theorem cover (k f t u j b : Nat)
    (size : 10 ≤ k) (cap : f ≤ k) (deg : 3 ≤ t) (order : u ≤ t)
    (fan : k ≤ t+u+j) (earlier : b ≤ j) (atCenter : b ≤ t)
    (count : 2*(t+u)+t*j ≤ 2*f+b) :
    j=0 ∧ f=k ∧ t+u=k := by
  have small := Nat.mul_le_mul_right j deg
  by_cases big : 4 ≤ t
  · have large := Nat.mul_le_mul_right j big
    omega
  · omega

theorem outside (k cut : Nat) (oddSet : k ≤ cut)
    (degree : cut+k+2 ≤ 2*k) : False := by omega

#print axioms center
#print axioms firstLeaf
#print axioms cover
#print axioms outside
end Overfull.MinusOne
