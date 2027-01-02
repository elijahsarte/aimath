import Mathlib.Data.Nat.Basic

/- OpenAI Codex. A matching of unusable transfers spends distinct vacancies. -/
namespace Pebbling.RelayPairs

theorem spare (W H T Q P left : ℕ) (mass : W=2*H+4+T) (unused : left≤3)
    (distinct : P≤H) (pool : W≤left+2*P+2*Q+2*(H-P)) :
    T < 2*Q := by omega

theorem price (E H h v s : ℕ) (many : H+2≤E)
    (fold : 5+E+(1-s)≤h) (empty : v≤H) : 10+v≤h+2+s := by omega

theorem third {V : Type*} (x z w : V) (ne : x ≠ z) :
    w ≠ z ∨ w ≠ x := by
  by_cases hz : w=z
  · exact Or.inr fun hx => ne (hx.symm.trans hz)
  exact Or.inl hz

#print axioms spare
#print axioms price
#print axioms third
end Pebbling.RelayPairs
