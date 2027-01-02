import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Nine-hole counts for branches with four indirect receipts. -/
namespace Pebbling.NineHoles

theorem vacancy (H E N : ℕ) (many : H+2≤E)
    (holes : 1+E+H+N≤9) (three : 3≤N) (vac : 1≤H) :
    H=1 ∧ N≤4 ∧ E≤4 := by omega

theorem hot (H E N z b : ℕ) (many : H+2+z+b≤E)
    (holes : 1+E+H+N+z+b≤9) (active : 1≤b) (used : 1≤z) :
    z+b≤3 ∧ E+N≤6 ∧ (z=2 → b=1 ∧ H=0 ∧ E=5 ∧ N=0) := by omega

theorem singleton (H E N Z D S P C : ℕ)
    (many : D+2*Z+2*S+2*H+8≤2*E)
    (credit : P≤Z) (small : E+N≤6)
    (required : 2*(E+N)≤2*P+2*H+S+C+E+N)
    (bound : C≤D+2*N) : False := by omega

theorem excess (E N H : ℕ) (many : H+2≤E)
    (holes : 1+E+H+N≤9) (live : 1≤H) :
    E+N≤7 ∧ H≤3 := by omega

#print axioms vacancy
#print axioms hot
#print axioms singleton
#print axioms excess
end Pebbling.NineHoles

namespace Pebbling.NineHoles

theorem deliveries (a b : ℕ) (tokens : a+b=10) : 4≤a/2+b/2 := by omega

theorem matched_loss (K P : ℕ) (small : K≤6) (single : P≤1) :
    K+P<8 := by omega

theorem triple_loss (E N H : ℕ) (many : H+2≤E)
    (holes : 1+E+H+N≤9) (vacant : 1≤H) (three : 3≤N) :
    H=1 ∧ N≤4 ∧ N<2*H+4 := by omega

#print axioms deliveries
#print axioms matched_loss
#print axioms triple_loss
end Pebbling.NineHoles
