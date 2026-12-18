import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Numerical implications of the exit charging argument. -/
namespace Pebbling.DetourCapacity

theorem excess (n far exceptional : ℕ)
    (charge : n+1+far+1 ≤ n+exceptional) : far+2≤exceptional := by omega

theorem local_token (s t j : ℕ) (stock : s+t≤3)
    (tight : (s+1)/2+t=3) (shared : j≤1) :
    s+t=3 ∧ s≤1 ∧ j<t := by omega

theorem packet (s t a b : ℕ) (stock : s+t=3) (receipt : 1≤t)
    (alternate : a+b=1) :
    s+(t-1)=2 ∧ a+b+1=2 ∧
    s+2*(t-1)+a+2*b+3+s+a=9 := by omega

theorem choose (h p q d e : ℕ) (large : 6≤h)
    (cost₁ : p≤9) (cost₂ : q≤9)
    (first : 8<p → 3≤d) (second : 8<q → 3≤e)
    (holes : d+e+1≤h) : p≤h+2 ∨ q≤h+2 := by omega

#print axioms excess
#print axioms local_token
#print axioms packet
#print axioms choose
end Pebbling.DetourCapacity
