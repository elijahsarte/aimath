import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Destination charges for horizontal detours. -/
namespace Pebbling.DetourBudget

theorem two_gateways (h H L s a : ℕ)
    (vacancies : 1+H+(H+2)+(1-s)+(1-a) ≤ h)
    (length : L+1 ≤ 2*H) :
    8+L ≤ h+2+s+a := by omega

theorem one_gateway (h H L s : ℕ)
    (vacancies : 1+H+(H+2)+(1-s) ≤ h)
    (length : L+2 ≤ 2*H) :
    8+L ≤ h+2+s := by omega

theorem paired (h s a t b : ℕ) (large : h ≥ 6)
    (vacancies : 3+(1-s)+(1-a)+(1-t)+(1-b) ≤ h) :
    9 ≤ h+2+s+a ∨ 9 ≤ h+2+t+b := by omega

theorem cross_packet (s t a b L : ℕ)
    (receipt : 1≤t) (emitter : s+t=3) (other : a+b=1) :
    s+t-1=2 ∧ a+b+1=2 ∧
    s+2*(t-1)+a+2*b+2+L+s+a=8+L ∧
    s+2*t+2+L+s=8+L := by omega

#print axioms two_gateways
#print axioms one_gateway
#print axioms paired
#print axioms cross_packet
end Pebbling.DetourBudget
