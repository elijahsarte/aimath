import Std

/- OpenAI Codex. Arithmetic certificates for the cycle prism dichotomy. -/
namespace CyclePrices

def oddThreshold (D : Nat) := (4*D-2)/3+1

theorem growth (d : Nat) (hd : 2 ≤ d) :
    2*d ≤ 2^d/2 + 3 ∧ 2*d + 2^d ≤ oddThreshold (2^d) + 3 := by
  unfold oddThreshold
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases he : d = 1
    · subst d
      decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    by_cases h : d = 2
    · subst d
      decide
    have hh : 8 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ d)
    omega

theorem odd_base (D L R a b m : Nat)
    (weight : 2*m ≤ L+R+a+b) (ends : a+b ≤ m)
    (left : L+b/2 < D) (right : R+a/2 < D) :
    m < oddThreshold D := by
  unfold oddThreshold
  omega

theorem even_packet (d t u v z k W : Nat) (hd : 2 ≤ d)
    (mass : t+u+v+z = 2*2^d)
    (nearL : 2*u < 2^d) (nearR : 2*v < 2^d)
    (odd : t+1 ≤ 2*k)
    (weights : 4*k ≤ W+2) (small : W < 2^d) :
    2^d-W ≤ z ∧ k+(2^d-W)+t ≤ 2^d ∧ 2^d/2+t ≤ 2^d := by
  have := (growth d hd).1
  omega

theorem odd_packet (d t u : Nat) (hd : 2 ≤ d)
    (odd : t+2 ≤ 2*d)
    (heavy : 2*oddThreshold (2^d) ≤ 2*u+t) :
    2^d ≤ u ∧ (2^d+t ≤ oddThreshold (2^d) ∨
      (t+2 = 2*d ∧ 2^d-1+t ≤ oddThreshold (2^d))) := by
  have := (growth d hd).2
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  omega

#print axioms growth
#print axioms odd_base
#print axioms even_packet
#print axioms odd_packet

/-- Interior sites have weights 2,4,8,..., so at most one occupied
site on each arm contributes less than three to 2A-3u. -/
theorem unique_direction (D A B u l r x y m : Nat)
    (left : 2*x+y+B ≤ D) (right : D < 2*y+x+A)
    (saving : 3*u+3*l ≤ 2*A+2) (other : 3*r ≤ 2*B)
    (cost : m+A ≤ D+x+u) :
    m+l+r ≤ oddThreshold D := by
  unfold oddThreshold
  omega

theorem both_directions (D A B u v l r x y m : Nat)
    (left : 2*x+y+B ≤ D) (right : 2*y+x+A ≤ D)
    (savingL : 3*u+6*l ≤ 4*A+1) (savingR : 3*v+6*r ≤ 4*B+1)
    (costL : m+A ≤ D+x+u) (costR : m+B ≤ D+y+v) :
    m+l+r ≤ oddThreshold D := by
  unfold oddThreshold
  omega

#print axioms unique_direction
#print axioms both_directions

/-- Outward transfer from interior sites costs f extra pebbles to
create e new far-end pebbles. The singleton case has no such fee. -/
theorem arm_charges (A u l e f P : Nat)
    (positions : l ≤ u) (weights : 2*u+2*l ≤ A+2) (basic : 2*u ≤ A)
    (pairs : 2*e ≤ u) (fee : f+e ≤ u) (empty : e = 0 → f = 0)
    (net : P+e = A) :
    3*(u-e)+3*l ≤ 2*P+2 ∧ 3*f+3*l ≤ 2*P ∧
    3*(u-e+f)+6*l ≤ 4*P+1 := by
  omega

theorem outward_unique (D P Q u f l r x y m : Nat)
    (left : 2*x+y+Q ≤ D) (right : D < 2*y+x+P)
    (saving : 3*u+3*l ≤ 2*P+2) (other : 3*f+3*r ≤ 2*Q)
    (cost : m+P ≤ D+x+u+f) :
    m+l+r ≤ oddThreshold D := by
  unfold oddThreshold
  omega

theorem outward_both (D P Q u v f g l r x y m : Nat)
    (left : 2*x+y+Q ≤ D) (right : 2*y+x+P ≤ D)
    (savingL : 3*(u+f)+6*l ≤ 4*P+1) (savingR : 3*(v+g)+6*r ≤ 4*Q+1)
    (costL : m+P ≤ D+x+u+g) (costR : m+Q ≤ D+y+v+f) :
    m+l+r ≤ oddThreshold D := by
  unfold oddThreshold
  omega

#print axioms arm_charges
#print axioms outward_unique
#print axioms outward_both
end CyclePrices
