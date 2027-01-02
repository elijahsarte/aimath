import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OverfullCampaign

theorem parity_range (k q t a s excess h r b d : ℕ)
    (order : k = t+q) (ports : 2*a+s*(q-1)+excess+b ≤ k)
    (marks : h ≤ a+excess) (rest : t = r+h) (gap : 2 ≤ q)
    (small : s ≤ a) (critical : q+2 ≤ s)
    (parity : d ≤ 1)
    (cap : k ≤ q*(q+1)*(q+1))
    (range : k*(q+3) ≤ (q*(q+2))*(q*(q+2)+1)+2*(q+2)*(q+1)+d*k) :
    q*(q+1)+b ≤ r ∧ k+b ≤ (q+1)*r ∧
    k*(t+2) + h ≤ h*h+2*s*(q+1)+2*k*r+d*k ∧ k ≤ 2*(q+r)*(q+r+1) := by
  have mono := Nat.mul_le_mul_right q critical
  rw [Nat.mul_sub,Nat.mul_one] at ports
  have low : q*(q+1)+b ≤ r := by
    rw [Nat.add_mul] at mono
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have minr : q*(q+1) ≤ r := by omega
  have arg : q*(q+2) ≤ q+r := by nlinarith
  have prod := Nat.mul_le_mul arg (Nat.add_le_add_right arg 1)
  have sat := Nat.mul_le_mul_right (q+1) critical
  have room := Nat.mul_le_mul_right (q+1) low
  have cheap := Nat.mul_le_mul_left k parity
  refine ⟨low,?_,?_,?_⟩
  · nlinarith
  · subst k
    subst t
    nlinarith
  · have step := Nat.mul_le_mul_right (q+1) arg
    have last := Nat.mul_le_mul_left (q+r) (Nat.add_le_add_right (Nat.le_add_right q r) 1)
    nlinarith

end OverfullCampaign
#print axioms OverfullCampaign.parity_range
