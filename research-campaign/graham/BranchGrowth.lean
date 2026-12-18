import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Branch growth and terminal obstruction. -/
namespace Pebbling.BranchGrowth

theorem local_capacity (m d R b J t : ℕ)
    (account : 2*R+d+2*b=2*m+2+J)
    (failure : R+t+2*b≤m+2) :
    t ≤ d ∨ (d=0 ∧ t=1 ∧ b=0 ∧ J=0 ∧ R=m+1) := by omega

theorem multi (stock q : ℕ) (bounded : stock+q≤3) :
    (2 ≤ stock → q≤(if stock=2 then 1 else 0)) ∧
    (stock≤1 → q≤(if stock=0 then 1 else 0) + 2*((stock+q)/2)) := by
  split_ifs <;> omega

theorem augmented (m d R b J t z : ℕ)
    (account : 2*R+d+2*b=2*m+2+J) (failure : R+t+2*b≤m+2+z) :
    t ≤ d+z ∨ (d=0 ∧ t=z+1 ∧ b=0 ∧ J=0 ∧ R=m+1) := by omega

theorem growth (E N H Z S D Q : ℕ)
    (slack : D+2*Z+2*S+2*H+4 ≤ 2*E)
    (routes : 4*(E+N) ≤ 2*H+Z+S+Q)
    (capacity : Q≤D+N) : False := by omega

theorem old_emitter (s t j : ℕ)
    (pile : s+t=3) (tight : (s+1)/2+t=3)
    (incoming : j≤1) : j<t := by omega

theorem pair (p q : ℕ) (earlier : p≤3) (cross : q≤4) :
    p+2+2+q≤11 := by omega

theorem triple (p : ℕ) (earlier : p≤3) : p+2+2+4+1≤12 := by omega

#print axioms local_capacity
#print axioms multi
#print axioms augmented
#print axioms growth
#print axioms old_emitter
#print axioms pair
#print axioms triple
end Pebbling.BranchGrowth
