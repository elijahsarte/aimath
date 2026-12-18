import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Opposite layer supply after one or two vertical routes. -/
namespace Pebbling.SixTarget

theorem receipts (base external d t loss : ℕ)
    (pattern : (base=3 ∧ external=4) ∨ (base=2 ∧ external=6))
    (one : d≤1) (two : t≤2) (spent : d+t≤2)
    (lost : loss≤1) (vertical : loss>0 → d=0 ∧ t=1) :
    4 ≤ base-d + (external-t+1-loss)/2 := by omega

theorem four (b v g : ℕ) (supply : 4≤b) (target : 2≤v+g) :
    4≤b/2+v+g := by omega

#print axioms receipts
#print axioms four
end Pebbling.SixTarget
