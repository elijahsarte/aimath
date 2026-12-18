import Mathlib.Data.Nat.Basic

/- OpenAI Codex. A single matching covers direct and second-neighbor reserves. -/
namespace Pebbling.DoubleMiddle

theorem selection (T H W N Z P R Q D : ℕ)
    (mass : W=2*H+4+T) (starts : W≤2*N)
    (disjoint : R+P≤H+Z) (savings : D+2*Z≤T)
    (anchor : N≤R+P+Q+1) : D<2*Q := by omega

theorem price (h E H v : ℕ) (many : 2+H≤E)
    (cost : v≤H) (holes : 9+E+H≤h) :
    13+2*v≤h+2 := by omega

theorem three (h E H : ℕ) (many : 3≤E)
    (vacancy : 1≤H) (fold : 9+E+H≤h) : 6+3+3+3≤h+2 := by omega

#print axioms selection
#print axioms price
#print axioms three
end Pebbling.DoubleMiddle
