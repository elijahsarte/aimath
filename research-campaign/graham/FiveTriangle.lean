import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Vertical supply and the six-hole base test. -/
namespace Pebbling.FiveTriangle

theorem doubled (direct extra loss : ℕ)
    (mode : (direct=1 ∧ extra=3 ∧ loss=0) ∨
            (direct=2 ∧ extra=2 ∧ loss≤1)) :
    4 ≤ 1+direct+(extra+1-loss)/2 := by omega

theorem single (direct extra : ℕ) (reserve : direct=1 ∧ extra=3) :
    4 ≤ 1+direct+(extra+1)/2 := by omega

theorem holeCount (a b c : ℕ) (count : 4+1+a+b+c≤7)
    (A : 1≤a) (B : 1≤b) : a=1 ∧ b=1 ∧ c=0 := by omega

theorem afterPath (direct external : ℕ)
    (left : direct+external=4) (retain : direct≥1) :
    4 ≤ 1+direct+(external+1)/2 := by omega

theorem throughGate (spare arrivals waste : ℕ)
    (unit : spare≤1) (supply : 4≤spare+arrivals)
    (leaves : arrivals+waste≤3) :
    spare=1 ∧ arrivals=3 ∧ waste=0 := by omega

#print axioms doubled
#print axioms single
#print axioms holeCount
#print axioms afterPath
#print axioms throughGate
end Pebbling.FiveTriangle
