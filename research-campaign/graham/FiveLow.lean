import Init

/- OpenAI Codex. Hole and relay budgets for at most one empty exit. -/
namespace Pebbling.FiveLow

theorem capacity (b live external vacant remaining : Nat)
    (exits : b ≤ 1) (tokens : live + external + remaining = 6)
    (limit : live ≤ 2*b) (cap : external + vacant + b ≤ 4)
    (void : b = 0 → vacant = 0) (support : vacant = 0 → remaining = 0)
    (packed : b = 1 → vacant + 2 ≤ 3) :
    b = 1 ∧ vacant = 1 ∧ 2 ≤ remaining := by omega

theorem all (live external remaining : Nat)
    (tokens : live + external + remaining = 6)
    (first : 2 ≤ remaining) (direct : 2 ≤ remaining → external = 0)
    (combine : 2 ≤ remaining → live = 0) :
    remaining = 6 := by omega

theorem split (first second : Nat)
    (sum : first + second = 6) (balanced : first = second) :
    ((first+1)/2/2 + 1)/2 + ((second+1)/2/2 + 1)/2 = 2 := by omega

#print axioms capacity
#print axioms all
#print axioms split
end Pebbling.FiveLow
