import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Reserving one representative for each matched vacancy. -/
namespace Pebbling.RelayMatching

theorem charge (s t b : ℕ) (stock : s+t ≤ 3) (oddStock : s≠2)
    (block : b=(s+t)/2) (reserve : ℕ) (fill : s+t=0 → reserve=1) :
    1+b ≤ (s+1)/2+t+reserve := by omega

theorem select (N Z D T Q P : ℕ) (survive : T+4 ≤ 2*N)
    (credit : D+2*Z≤T) (matched : P≤Z) (anchor : N≤P+Q+1) :
    D<2*Q := by omega

theorem price (E H d Z h : ℕ)
    (budget : 2*H+4+d+2*Z ≤ 2*E)
    (reserve : 1≤Z) (fold : 6+E≤h) :
    10 ≤ h+2 ∧ (2 ≤ d → 12 ≤ h+2) := by omega

theorem maximal {X Y : Type*} (edge : X → Y → Prop)
    (used : X → Prop) (filled : Y → Prop)
    (closed : ∀ x y, edge x y → used x ∨ filled y)
    (x : X) (free : ¬used x) :
    ∀ y, edge x y → filled y :=
  fun y h => (closed x y h).resolve_left free

#print axioms charge
#print axioms select
#print axioms price
#print axioms maximal
end Pebbling.RelayMatching
