import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Strict quotient witness arithmetic. D is total
deficiency, d is the deficiency of the merged shore before merging. -/
namespace OverfullResearch.EvenMerge

theorem force (D d c s e : ℕ) (total : 10 ≤ D) (pair : 5 ≤ d)
    (conn : 2 ≤ c) (two : c=2 → d=0 ∨ D=d)
    (degree : 2*e+c+d=5*(2*s+2)) (over : 5*s<e) :
    d=5 ∧ c=3 := by omega

/-- l counts low vertices, t counts degree-three vertices, e counts
internal edges in the complement, h counts edges between low vertices.
The upper bounds use Vizing adjacency, with a separate bound when a
major lacks three degree-four choices. -/
theorem impossible (l t e h : ℕ) (size : l≤6) (three : t≤l)
    (defect : l+t=5 ∨ l+t=7)
    (dense : 2*e+3+l+t=30) (low : 2*h+t ≤ 2*l)
    (small : l=3 → h≤1)
    (m3 : l=3 → e≤h+6+3)
    (m2 : l=4 → e≤h+6+1)
    (few : l=4 → t≥2 → e≤h+4+1)
    (m1 : l=5 → e≤h+3)
    (m0 : l=6 → e≤h) : False := by omega

theorem short (l t e : ℕ) (size : l≤4) (three : t≤l)
    (dense : 2*e+3+l+t=20)
    (bound : e≤4) : False := by omega

#print axioms short
#print axioms force
#print axioms impossible
end OverfullResearch.EvenMerge
