import Init

/- OpenAI Codex. B is the complement of a strict odd set.
t,f,m count degree 3,4,5 vertices of B. k counts internal
three-major incidences, q the majors touched by those edges. -/
namespace Overfull.SevenCut

theorem classify (t f m k q c : Nat)
    (profile : t ≤ 2 ∧ 2*t+f ≤ 6)
    (size : t+f+m ≤ 7) (odd : (t+f+m)%2 = 1)
    (excess : 3+c ≤ 2*t+f) (parity : (2*t+f+c)%2 = 1)
    (touch : k ≤ 2*q ∧ q ≤ m)
    (one : t=1 → k≤q)
    (contacts : 3*t+2*f+q ≤ 3*m+c)
    (few : m≤2 → m≤c)
    (three : m≤3 → 3*t+q ≤ c+k) :
    t+f+m=7 ∧ c≤2 ∧ (c=2 → t=2 ∧ f=1 ∧ m=4) := by
  omega

theorem twoCut (internal external majorEdges : Nat)
    (low : internal+external=10) (cut : external≤2)
    (cap : internal≤8) (degree : 20=internal+2*majorEdges+(2-external)) :
    internal=8 ∧ external=2 ∧ majorEdges=6 := by omega

#print axioms classify
#print axioms twoCut
end Overfull.SevenCut
