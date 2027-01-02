import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Deficit exhaustion for the six-hole test. -/
namespace Pebbling.SixShared

theorem width (E H : ℕ) (charge : H+2≤E) (holes : E+3≤6) :
    (E=2 ∧ H=0) ∨ (E=3 ∧ H≤1) := by omega

theorem forced (a b slack ja jb : ℕ)
    (budget : a+b+slack≤2) (ha : 0<a) (hb : 0<b)
    (ea : a=ja) (eb : b=jb) :
    a=1 ∧ b=1 ∧ slack=0 ∧ ja=1 ∧ jb=1 := by omega

theorem vacant (holes gateways exits deficit : ℕ)
    (two : holes+gateways+exits=2)
    (cost : 2*holes+2*gateways+deficit≤2) :
    exits=2 ∨ (exits=1 ∧ deficit=0) := by omega

#print axioms width
#print axioms forced
#print axioms vacant
end Pebbling.SixShared
