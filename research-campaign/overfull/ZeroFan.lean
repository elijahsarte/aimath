import Init

/- OpenAI Codex. Numerical parts of the odd-shore fan argument. -/
namespace Overfull.ZeroFan

theorem fan (r l D a missing : Nat)
    (two : 2 ≤ l) (pos : 1 ≤ r)
    (many : l*r + 1 ≤ missing + D) (few : missing + 1 ≤ l + a) :
    2*r ≤ D + a := by
  have h := Nat.mul_le_mul_right (r-1) two
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at h
  have := Nat.mul_le_mul_left l pos
  simp only [Nat.mul_one] at this
  omega

theorem cycle (W D M z r f : Nat)
    (marks : 2*W + D ≤ z) (split : r + W = z)
    (holes : f + D + M = z) (many : 2 ≤ W) :
    f ≤ r + W ∧ D + 2 < 2*r := by omega

theorem lone (W D M z r f : Nat)
    (marks : 2*W + D ≤ z) (split : r + W = z)
    (holes : f + D + M = z) (few : W ≤ 1) (need : r < f) :
    W = 1 ∧ D = 0 ∧ M = 0 ∧ f = r+1 ∧ D+1 < 2*r := by omega

theorem star (n z r C s : Nat)
    (size : 11 ≤ n) (ports : 2*z ≤ n)
    (core : n ≤ r + z + 3) (zeros : r + 1 + s = z + C)
    (singles : C ≤ r) (ends : s ≤ 2) :
    2+s ≤ z+1 ∧ 2+s < 2*r ∧ z+1 = (r-C)+(2+s) := by omega

theorem loops (r F C D odd delta slots : Nat)
    (small : F+C ≤ r) (omissions : delta+r = 2*F+C+D)
    (lost : odd ≤ delta) (available : 2*slots+odd+C = r*r+D) :
    r*(r-1) ≤ 2*slots := by
  rw [Nat.mul_sub, Nat.mul_one]
  omega

#print axioms fan
#print axioms cycle
#print axioms lone
#print axioms star
#print axioms loops
end Overfull.ZeroFan
