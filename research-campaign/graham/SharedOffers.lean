import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Twice the exceptional charge is W. -/
namespace Pebbling.SharedOffers

theorem relay (t d : ℕ) (vac : d ≤ 1) :
    t ≤ 2*((t+(1-d))/2)+d := by omega

theorem force (W H L q R m b : ℕ)
    (localCount : W ≤ L) (pool : L ≤ 2*q+H)
    (weights : 2*(m+1+H+2) ≤ 2*R+W+2*b) :
    m+3 ≤ R+q+b := by omega

theorem enough (W H L q : ℕ)
    (weight : 2*(H+2) ≤ W) (localCount : W ≤ L)
    (pool : L ≤ 2*q+H) : 2 ≤ q := by omega

theorem empty_exits (h E H a : ℕ)
    (excess : H+2 ≤ E) (holes : 1+H+E+4+4*a ≤ h) (small : a≤2) :
    (a=0 ∧ H=0 ∧ 9≤h+2) ∨ (a=0 ∧ 10≤h+2) ∨
    (a=1 ∧ 13≤h+2) ∨ 16≤h+2 := by omega

theorem occupied_exit (h E H a : ℕ) (large : 6≤h)
    (excess : H+2 ≤ E) (holes : 1+H+E+a ≤ h) :
    9≤h+2 ∨ H=0 ∨ a<2 := by omega

#print axioms relay
#print axioms force
#print axioms enough
#print axioms empty_exits
#print axioms occupied_exit
end Pebbling.SharedOffers
