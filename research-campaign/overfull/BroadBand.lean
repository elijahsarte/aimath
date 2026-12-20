import Init

/- OpenAI Codex. Palette n−2, first star prescribed. -/
namespace Overfull.BroadBand

theorem nextStar (n d t s j : Nat) (size : 2*d+12 ≤ n) (large : 4 ≤ t)
    (order : s ≤ t) (holes : 2*(t+s)+(t-1)*j ≤ 2*(n+d))
    (third : 2*t+s ≤ n+d+2) : t+s+j+1 < n := by
  by_cases hj : j ≤ 1
  · omega
  have lo := Nat.mul_le_mul_left (t-4) (show 2 ≤ j by omega)
  have eq : (t-1)*j = (t-4)*j + 3*j := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem low (n d j : Nat) (size : 2*d+12 ≤ n)
    (budget : 4*j+8 ≤ 2*(n+d)) :
    3 ≤ n-4-j ∧ 4 ≤ n-4-(2*d+3) := by omega

theorem hall (n d c : Nat) (size : 2*d+12 ≤ n)
    (slots : 2*c = n+2*d) : 2 ≤ n-2-c := by omega

theorem window (n d h e s t j : Nat) (size : 6*d+12 ≤ n)
    (few : h ≤ 1) (excess : e = 2*d+h)
    (pair : s+t ≤ e+4) (done : j ≤ e+3) :
    t+2 ≤ n-1-s-j ∧ 5 ≤ n-2-e-4 := by omega

theorem evenPair (n d h e a b : Nat) (size : 6*d+12 ≤ n)
    (few : h ≤ 1) (excess : e = 2*d+h)
    (types : n ≤ a+b+h+e) : n < 3*a ∨ n < 3*b := by omega

theorem oddPair (n d h e a : Nat) (size : 6*d+12 ≤ n)
    (few : h ≤ 1) (excess : e = 2*d+h)
    (types : n ≤ a+2*(d+1)+h+e) : n < 3*a := by omega

theorem reserve (n d h e c : Nat) (size : 6*d+12 ≤ n)
    (excess : e = 2*d+h)
    (allTwo : h = 0) (ports : n+2*d ≤ 2*c) :
    1 ≤ c-2-2-2*e := by omega

#print axioms nextStar
#print axioms low
#print axioms hall
#print axioms window
#print axioms evenPair
#print axioms oddPair
#print axioms reserve
end Overfull.BroadBand
