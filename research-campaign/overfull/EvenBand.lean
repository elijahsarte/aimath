import Init

/- OpenAI Codex. Extra missing pairs allowed at palette n−2. -/
namespace Overfull.EvenBand

theorem high (n d t s j : Nat) (size : 8*d+14 ≤ n) (large : 4 ≤ t)
    (order : s ≤ t) (holes : 2*(t+s)+(t-1)*j ≤ 2*(n+d))
    (failed : n ≤ t+s+j+1) : j = 0 ∧ n ≤ t+s+1 := by
  have lo := Nat.mul_le_mul_right j (show 3 ≤ t-1 by omega)
  by_cases hj : j = 0
  · omega
  have hi := Nat.mul_le_mul_left (t-3) (show 1 ≤ j by omega)
  have eq : (t-1)*j = (t-3)*j + 2*j := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem uniqueness (n d t s z : Nat) (size : 8*d+14 ≤ n)
    (cap : 2*t ≤ n+2*d+2) (order : s ≤ t)
    (pair : n ≤ t+s+1) (third : z+t+s ≤ n+d+2) :
    d+3 < s ∧ z < s ∧ t+z+1 < n := by omega

theorem specialFree (n d c : Nat) (size : 8*d+14 ≤ n)
    (slots : 2*c = n+2*d) : c < n-2 := by omega

theorem pathWindow (n d h e : Nat) (size : 8*d+14 ≤ n) (few : h ≤ 1)
    (budget : e = 2*d+h) :
    h+3*e < n-h-e ∧ e+4 ≤ n-2-(e+1)-(e+3) ∧ 5 ≤ n-2-e-4 := by omega

theorem specialRemains (n d h e c : Nat) (size : 8*d+14 ≤ n)
    (few : h ≤ 1) (budget : e = 2*d+h) (slots : 2*c = n+2*d) :
    1 ≤ c-2-2-2*e := by omega

theorem marked (n d j : Nat) (size : 8*d+14 ≤ n)
    (budget : 4*j+8 ≤ 2*(n+d)) :
    3 ≤ n-4-j ∧ 4 ≤ n-4-(2*d+3) := by omega

#print axioms high
#print axioms uniqueness
#print axioms specialFree
#print axioms pathWindow
#print axioms specialRemains
#print axioms marked
end Overfull.EvenBand
