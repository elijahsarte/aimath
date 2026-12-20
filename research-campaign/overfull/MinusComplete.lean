import Init

/- OpenAI Codex. Numerical implications for the two-star and path reductions. -/
namespace Overfull.MinusComplete

theorem stars (n k g both singles : Nat) (palette : n = k+1)
    (vertices : n = 2+g+both+singles) (ports : k = 2*both+singles) :
    both = g+1 ∧ singles+2*g+3 = n := by omega

theorem twoZeros (k u v r : Nat) (size : 19 ≤ k)
    (order : u ≤ v) (total : u+v = k) (common : 3 ≤ u) (group : r+3 = v) :
    7 ≤ r ∧ v < k-2 ∧ u < k-4 := by omega

theorem firstCenter (k v l : Nat) (budget : v < k-2) :
    l-1+v < k-2+(l-1) := by omega

theorem secondCenter (k u l : Nat) (nonempty : 1 ≤ l) (budget : u < k-4) :
    l-1+u < k-3+(l-2) := by omega

theorem low (r l : Nat) (nonempty : 1 ≤ l) (reserve : 3 ≤ r) :
    l-1+2 < r+1+(l-2) := by omega

theorem pathFan (l paid free special : Nat) (nonempty : 1 ≤ l)
    (edges : special ≤ 2)
    (cases : (4 ≤ free ∨ 2 ≤ paid ∨ special ≤ 1))
    (reserve : 3 ≤ free) :
    l-1+special < free+(l-2)+paid := by omega

theorem laterEdge (k used tips : Nat) (size : 19 ≤ k)
    (removed : used ≤ 8) (cap : k ≤ used+2*tips) :
    3 ≤ tips := by omega

#print axioms stars
#print axioms twoZeros
#print axioms firstCenter
#print axioms secondCenter
#print axioms low
#print axioms pathFan
#print axioms laterEdge
end Overfull.MinusComplete
