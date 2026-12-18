import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Redirect one of the emitter's own tokens. -/
namespace Pebbling.ReturnRelay

theorem reserve (W T H Q lost : ℕ) (mass : W=2*H+4+T)
    (skip : lost ≤ 3) (pool : W ≤ lost+2*Q+2*H) : T < 2*Q := by omega

theorem packets (s t a b cost : ℕ) (stock : s+t=3) (donor : 1 ≤ t)
    (other : a+b=1) (relay : cost≤4) :
    s+(t-1)=2 ∧ a+b+1=2 ∧ s+2*(t-1)+a+2*b+cost≤10 := by omega

theorem external (s t cost : ℕ) (stock : s+t=3) (relay : cost≤4) :
    s+2*t+cost≤10 := by omega

theorem donor {V : Type*} (a b c x : V)
    (cap : a=x → b=x → c=x → False) : a≠x ∨ b≠x ∨ c≠x := by
  by_cases ha : a=x
  · by_cases hb : b=x
    · exact Or.inr (Or.inr (cap ha hb))
    exact Or.inr (Or.inl hb)
  exact Or.inl ha

#print axioms reserve
#print axioms packets
#print axioms external
#print axioms donor
end Pebbling.ReturnRelay
