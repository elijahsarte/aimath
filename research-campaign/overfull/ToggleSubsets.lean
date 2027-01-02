import Std

/- OpenAI Codex. Hereditary closure of odd-shore toggle bounds. -/
namespace OverfullCuts

def SubsetCaps (w b j C : Nat) : Prop :=
  ∀ a d : Nat, a ≤ w → d ≤ b → 4 ≤ a+d →
    (a+d-2)*C + 2 ≤ a+d + 2*j + 2*(a*d) ∧
    (a+d+a-3)*C + (a+d) + a*a ≤ 2*j + 2*(a*(a+d))

theorem hereditary_cap {w b j C : Nat} (size : 4 ≤ w+b) (hj : 2 ≤ j)
    (caps : SubsetCaps w b j C) :
    C ≤ j+1 ∨ (w = 2 ∧ b = 2 ∧ j = 2 ∧ C = 4) := by
  by_cases hw : 4 ≤ w
  · have h := (caps 4 0 hw (by omega) (by decide)).2
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h
    omega
  by_cases hb : 4 ≤ b
  · have h := (caps 0 4 (by omega) hb (by decide)).1
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h
    omega
  by_cases ha : 3 ≤ w
  · have h := (caps 3 1 ha (by omega) (by decide)).2
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h
    omega
  by_cases hd : 3 ≤ b
  · have h := (caps 1 3 (by omega) hd (by decide)).2
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h
    omega
  have h := (caps 2 2 (by omega) (by omega) (by decide)).2
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at h
  omega

theorem incidence_cap {r j C D Q : Nat} (toggles : r*(C+1) ≤ D+2*Q)
    (ends : Q ≤ 2*C) (budget : D+2 ≤ 2*r+2*j) :
    r*C+2 ≤ 4*C+r+2*j := by
  rw [Nat.mul_succ] at toggles
  omega

#print axioms hereditary_cap
#print axioms incidence_cap
end OverfullCuts
