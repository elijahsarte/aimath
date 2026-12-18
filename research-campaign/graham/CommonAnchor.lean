import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Reuse one origin in separate branch tests. -/
namespace Pebbling.CommonAnchor

theorem assign (N q T D : ℕ) (many : T+4≤2*N)
    (charge : D≤T) (one : N≤q+1) : D<2*q := by omega

theorem test (m R b d J q : ℕ)
    (account : 2*R+d+2*b=2*m+2+J)
    (hit : d<2*q) : m+3 ≤ R+(q+1)+b := by omega

theorem distinct {V : Type*} (origin : V → V) (x z u : V)
    (different : origin x ≠ origin z) (eq : x=u) : z≠u :=
  fun h => different (congrArg origin (eq.trans h.symm))

#print axioms assign
#print axioms test
#print axioms distinct
end Pebbling.CommonAnchor
