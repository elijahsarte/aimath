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
end CyclePrices
