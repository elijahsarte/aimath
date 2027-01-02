import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OverfullCampaign

theorem cubic (k q t a s excess h r b : ℕ)
    (order : k = t+q) (ports : 2*a+s*(q-1)+excess+b ≤ k)
    (marks : h ≤ a+excess) (rest : t = r+h) (gap : 2 ≤ q)
    (small : s ≤ a) (critical : q+2 ≤ s) (range : k ≤ (q+1)*(q*q+2)) :
    q*(q+1) ≤ r ∧ k+b ≤ (q+1)*r ∧
    k*(t+2) + h ≤ h*h+2*s*(q+1)+2*k*r ∧ k ≤ 2*(q+r)*(q+r+1) := by
  have mono := Nat.mul_le_mul_right q critical
  rw [Nat.mul_sub,Nat.mul_one] at ports
  have rb : 2*(q*(q+1))+b ≤ 2*r := by
    rw [Nat.add_mul] at mono
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have low : q*(q+1) ≤ r := by omega
  have more := Nat.mul_le_mul_left (q-1) low
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at more
  have sq := Nat.mul_le_mul low low
  have prod := Nat.mul_le_mul_left (2*q+1) low
  have test := Nat.mul_le_mul_left (q+3) range
  have sat := Nat.mul_le_mul_right (q+1) critical
  subst k
  subst t
  refine ⟨low,?_,?_,?_⟩
  · have hq := Nat.mul_le_mul_left q low
    nlinarith
  · nlinarith
  · nlinarith

end OverfullCampaign
#print axioms OverfullCampaign.cubic
