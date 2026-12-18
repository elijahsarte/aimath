import Mathlib.Data.Nat.Basic

/- OpenAI Codex. One singleton with two gateways after isolating a column. -/
namespace Pebbling.FiveIsolated

theorem mixed (b c y z t extra : ℕ) (count : b+c+y+z+t+extra≤2)
    (by' : 1≤b+y) (bt : 1≤b+t) (cz : 1≤c+z) (ct : 1≤c+t) :
    b=1 ∧ c=1 ∧ y=0 ∧ z=0 ∧ t=0 ∧ extra=0 := by omega

theorem capacity (isolated single double : ℕ)
    (tokens : isolated+single+double=6)
    (bound : single+2*double≤2*(4-isolated))
    (one : single>0) (claim : isolated>0)
    (routes : isolated+3≤4) :
    isolated=1 ∧ ((single=5 ∧ double=0) ∨ (single=4 ∧ double=1)) := by omega

#print axioms mixed
#print axioms capacity
end Pebbling.FiveIsolated
