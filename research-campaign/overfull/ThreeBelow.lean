import Init

/- OpenAI Codex. Fan and matching inequalities at k = n−3. -/
namespace Overfull.ThreeBelow

theorem split (n h e f : Nat) (sum : 2*f+h=3*n+e)
    (range : 2*f+3≤3*n) : e+3≤h := by omega

theorem disjoint (n h m : Nat) (size : 21≤n) (far : 3*h≤n)
    (left : n≤m+5) :
    m+h+5≤2*m ∧ h+7≤n-3 ∧ 7≤n-6-(h-3) := by omega

theorem close (n h high : Nat) (size : 21≤n)
    (count : high+3≤h) (rest : high+h≤n) :
    5≤n-5-high := by omega

theorem firstStar (n h t s j M q z : Nat) (size : 21≤n) (tips : h≤n)
    (center : t≤M) (leaf : s≤M) (order : j+h≤n+q)
    (charge : t+s+M+j≤h+7+q)
    (marks : (q=2 ∧ z=1) ∨ (q=0 ∧ z=2)) :
    t+s+j+z≤n := by omega

theorem fan (t s j K l z : Nat) (many : 2≤t) (miss : 2≤s)
    (palette : t+s+j+z≤K+3) :
    l-1+(t-2)<K-(s-2)-j+(l-1-z) := by omega

theorem finish (l : Nat) : l<4+(l-3) ∧ l<3+(l-2) ∧ l-1<3+(l-3) := by omega

#print axioms split
#print axioms disjoint
#print axioms close
#print axioms firstStar
#print axioms fan
#print axioms finish
end Overfull.ThreeBelow
