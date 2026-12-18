import Mathlib.Data.Nat.Basic

/- OpenAI Codex. Delete every donor touching a vacant intermediate. -/
namespace Pebbling.LiveRelays

theorem remaining (W H T live : ℕ) (mass : W=2*H+4+T)
    (deleted : W≤live+2*H) : T+4≤live := by omega

theorem through_hole (E H h v s : ℕ) (many : H+2≤E)
    (fold : 5+E+(1-s)≤h) (empty : v≤H) : 10+v≤h+2+s := by omega

theorem price (E H h a d : ℕ) (many : 2*H+4+d≤2*E)
    (fold : 5+E+a≤h) :
    9≤h+2 ∧ (a=0 ∨ 10≤h+2) ∧
    (d<2 ∨ 10≤h+2) ∧ (d<2 ∨ a=0 ∨ 11≤h+2) ∧
    (d<4 ∨ a=0 ∨ 12≤h+2) := by omega

theorem deficit (d m z R J : ℕ) (count : R+z=m)
    (account : 2*R+d=2*m+2+J) : 2+2*z≤d := by omega

theorem capacity (T live missed D q : ℕ) (many : T+4≤live)
    (loss : missed≤1) (charge : D≤T)
    (reached : live≤2*q+missed) : D+2<2*q := by omega

#print axioms remaining
#print axioms through_hole
#print axioms price
#print axioms deficit
#print axioms capacity
end Pebbling.LiveRelays
