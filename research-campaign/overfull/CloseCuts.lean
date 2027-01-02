import Std

namespace OverfullCuts

-- OpenAI Codex. Arithmetic core of the close-cut argument.
theorem endpoint (a b s : Nat) (lo : a ≤ s) (hi : s ≤ b) :
    a*b ≤ s*(a+b-s) := by
  have eq' : b = (b-s)+s := by omega
  have e : a+b-s = a+(b-s) := by omega
  rw [e, Nat.mul_add, Nat.mul_comm s a]
  have h : a*b = a*(b-s)+a*s := by rw [← Nat.mul_add, ← eq']
  have := Nat.mul_le_mul_right (b-s) lo
  omega

theorem corner (k j s : Nat) (j2 : 2 ≤ j) (large : 6*j+5 ≤ k)
    (bound : s*(k+1-s) ≤ 3*k+2*j-2) :
    s ≤ 3 ∨ k-2 ≤ s := by
  apply Classical.byContradiction; intro bad
  have h := endpoint 4 (k-3) s (by omega) (by omega)
  rw [show 4+(k-3) = k+1 by omega] at h
  omega

theorem three (k j s t u : Nat) (j2 : 2 ≤ j) (large : 6*j+5 ≤ k)
    (hs : k-2 ≤ s) (ht : k-2 ≤ t) (hu : k-2 ≤ u)
    (order : s+t+u+4 ≤ 3*k)
    (bound : s*(k+1-s)+t*(k+1-t)+u*(k+1-u) ≤ 5*k+2*j-4) :
    False := by
  have a := Nat.mul_le_mul_right (k+1-s) hs
  have b := Nat.mul_le_mul_right (k+1-t) ht
  have c := Nat.mul_le_mul_right (k+1-u) hu
  have d := Nat.mul_le_mul_left (k-2)
    (show 6 ≤ (k+1-s)+(k+1-t)+(k+1-u) by omega)
  rw [Nat.mul_add, Nat.mul_add] at d
  omega

theorem shore (k j s : Nat) (j2 : 2 ≤ j) (large : 6*j+5 ≤ k)
    (two : 2 ≤ s) (bound : s*(k-1-s) ≤ k+2*j-1) : 10 ≤ s := by
  apply Classical.byContradiction; intro bad
  have h := endpoint 2 (k-3) s two (by omega)
  rw [show 2+(k-3) = k-1 by omega] at h
  omega

theorem difference (k j s : Nat) (j2 : 2 ≤ j) (large : 6*j+5 ≤ k)
    (small : s ≤ 6) (bound : s*(k-1-s) ≤ 2*k+2*j-2) : s ≤ 2 := by
  apply Classical.byContradiction; intro bad
  have h := endpoint 3 (k-4) s (by omega) (by omega)
  rw [show 3+(k-4) = k-1 by omega] at h
  omega

end OverfullCuts
#print axioms OverfullCuts.corner
#print axioms OverfullCuts.three
#print axioms OverfullCuts.shore
#print axioms OverfullCuts.difference
