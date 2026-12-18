import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Two auxiliary branches under adaptive charging. -/
namespace Pebbling.AuxiliaryExits

theorem forced (m R E H q : ℕ)
    (account : m+1+H+2 ≤ R+E)
    (survive : E ≤ q+H) : m+3 ≤ R+q := by omega

theorem blocked (m R E H q : ℕ)
    (account : m+H+2 ≤ R+E) (survive : E ≤ q+H)
    (failure : R+q ≤ m) : False := by omega

theorem affordable (h a b : ℕ)
    (fold : 6+a+b ≤ h) :
    8+2*a ≤ h+2 ∨ 8+2*b ≤ h+2 := by omega

theorem trace_price (s t q a : ℕ)
    (units : s+t+q=4) (offers : q ≤ 2*a ∨ (2 ≤ a+s ∧ q ≤ 2+a))
    :
    s+2*t+3*q ≤ 8+2*a := by omega

#print axioms forced
#print axioms blocked
#print axioms affordable
#print axioms trace_price
end Pebbling.AuxiliaryExits
