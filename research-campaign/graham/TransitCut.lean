import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Accounting at the last marked-site transit cut.
The graph path selection is external to these statements. -/
namespace Pebbling.TransitCut

theorem short_branch (i j : ℕ) (both : 0<i ∧ 0<j) (budget : i+j≤3) :
    (i=1 ∧ j≤2) ∨ (j=1 ∧ i≤2) := by omega

/-- Two units must leave the transit vertex. At most three arrive,
and at most one spare can be used there. -/
theorem forced (a spare : ℕ) (bound : a≤3) (single : spare≤1)
    (demand : 2≤(a+spare)/2) : a=3 ∧ spare=1 := by omega

theorem spare_gateway (used : ℕ) (small : used≤2) :
    2 ≤ (5-used+1)/2 := by omega

theorem vacant (d t relay : ℕ) (arrivals : 3≤d) (spare : 1≤t)
    (extra : 1≤relay) : 2≤((d+1)/2+t+relay)/2 := by omega

theorem occupied (d : ℕ) (arrivals : 3≤d) : 2≤(d+1)/2 := by omega

theorem join_at_hole (d t remaining : ℕ) (hD : 1≤d) (hT : 1≤t)
    (left : remaining+3=5) : 2≤(d+1)/2+t ∧ 1≤remaining := by omega

#print axioms short_branch
#print axioms forced
#print axioms spare_gateway
#print axioms vacant
#print axioms occupied
#print axioms join_at_hole
end Pebbling.TransitCut
