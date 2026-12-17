import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Counting reductions for a prism test with two gateways. -/
namespace Pebbling.ManyExits

theorem residual (b h j q m F : ℕ) (holes : h=b+1)
    (available : m+j+q=b) (tokens : F+j+q=h+1) :
    F=m+2 ∧ 2*m<2*F := by omega

theorem exceptional (m j q : ℕ) (width : 2≤m) (sites : m+j+q=3) :
    (j=0 ∧ q=0) ∨ (j=1 ∧ q=0) ∨ (j=0 ∧ q=1) := by omega

theorem sources (s c : ℕ) (missing : 1≤c) (budget : 3+1+c+s≤6) :
    s≤1 := by omega

theorem three_exits (j F L : ℕ) (pairs : F+j=6) (claims : j≤3)
    (live : F≤L) (capacity : L≤2*(3-j)) :
    j=0 ∧ F=6 ∧ L=6 := by omega

#print axioms residual
#print axioms exceptional
#print axioms sources
#print axioms three_exits
end Pebbling.ManyExits
