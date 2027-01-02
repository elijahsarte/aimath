import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Each ordinary branch must become tight after one arrival. -/
namespace Pebbling.TenBranches

theorem tight (m R b J : ℕ) (balanced : 2*R+2*b=2*m+2+J)
    (blocked : b≤1) (no_delivery : R+1+2*b≤m+2) :
    b=0 ∧ J=0 ∧ R=m+1 := by omega

theorem emitter (s t added : ℕ) (stock : s+t+added=3)
    (ceiling : (s+1)/2+t+added=3) (one : added≤1) :
    s≤1 ∧ 1≤t ∧ (added=0 → 2≤t) := by omega

theorem count (u a b c : ℕ) (width : 4≤u)
    (inside : u+a+b+c≤10) (other : 4≤a) (first : 1≤b) (second : 1≤c) :
    u=4 ∧ a=4 ∧ b=1 ∧ c=1 := by omega

#print axioms tight
#print axioms emitter
#print axioms count
end Pebbling.TenBranches
