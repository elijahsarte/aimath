import Init.Omega

namespace OverfullCampaign

theorem borderline (t s b r k c odd : Nat)
    (order : t = r+s) (palette : k = t+1) (degree : c = 2*s+b)
    (cap : c ≤ k) (size : 2 ≤ t)
    (parity : (t%2 = 0 ∧ c ≤ t ∧ odd = c) ∨ (t%2 = 1 ∧ odd = k-c)) :
    (s+1 ≤ r ∨ (r = s ∧ b = 0) ∨ (r+1 = s ∧ c = k ∧ b = 0)) ∧
    odd+b ≤ 2*r := by omega

theorem splitRange (k q t a s excess h r : Nat)
    (order : k = t+q) (ports : 2*a+s*(q-1)+excess ≤ k)
    (marks : h ≤ a+excess) (rest : t = r+h) (gap : 2 ≤ q)
    (critical : q+2 ≤ s)
    (range : excess = 0 ∨ k ≤ 2*q*(q+1)) (sat : s ≤ a) :
    k ≤ 2*r ∧ h+1 ≤ r ∧ k ≤ q*r := by
  have cost : s*(q-1) = s*q-s := by rw [Nat.mul_sub, Nat.mul_one]
  have lower : 2*q ≤ s*(q-1) := by
    have mono := Nat.mul_le_mul_right (q-1) critical
    rw [Nat.add_mul, Nat.mul_sub, Nat.mul_one, Nat.two_mul] at mono
    have := Nat.mul_le_mul_left q gap
    rw [Nat.mul_two] at this
    omega
  have wide : k ≤ 2*r := by
    rcases range with zero|small
    · omega
    have mono := Nat.mul_le_mul_right q critical
    rw [Nat.add_mul,Nat.two_mul] at mono
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.two_mul,Nat.two_mul] at small
    omega
  have cap := Nat.mul_le_mul_right r gap
  omega

end OverfullCampaign
#print axioms OverfullCampaign.borderline
#print axioms OverfullCampaign.splitRange
