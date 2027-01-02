import Init

/- OpenAI Codex. The first star in the regular completion. -/
namespace Overfull.OddBand

theorem reserve (k n d u j s p : Nat)
    (deficit : 3 ≤ u)
    (ports : s+p = k) (incidence : n+d+j+u = n+s) :
    p+(d+1)+2 ≤ k := by omega

theorem candidate (k d p m left : Nat)
    (free : p+(d+1)+2 ≤ k) (count : left+m=d+1) :
    left ≤ k-p-m-2 := by omega

theorem firstStar (n d t s : Nat) (size : 8*d+14 ≤ n)
    (large : n ≤ t+s+1) (order : s ≤ t)
    (charged : t+t+s ≤ n+d+2) : False := by omega

theorem pair (n d h e : Nat) (size : 9*d+9 ≤ n) (few : h ≤ 1)
    (excess : e = 2*d+h) :
    h+3*e+4*(d+1) < n+d := by omega

theorem distinct (L a b : Nat) (ha : a < L) (hb : b < L)
    : a+b < 2*L := by omega

#print axioms reserve
#print axioms candidate
#print axioms firstStar
#print axioms pair
#print axioms distinct
end Overfull.OddBand
