import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OverfullCampaign

theorem no_isolated_zero (q s z t k m : ℕ) (gap : 2 ≤ q) (sat : 1 ≤ s)
    (order : k = t+q) (fan : q+z+1 ≤ m+s)
    (budget : s*(q+1)+m+(t-z-s-1) ≤ k) : False := by
  have bound := Nat.mul_le_mul_left s gap
  rw [Nat.mul_add,Nat.mul_one] at budget
  omega

theorem zero_mark_budget (q s k h r b : ℕ)
    (gap : 2 ≤ q) (critical : q+2 ≤ s) (order : k = q+h+r)
    (positive : 2*h+s*(q-1)+b ≤ k) :
    h+1 ≤ r ∧ k+b ≤ (q+1)*r := by
  have sat := Nat.mul_le_mul_right (q-1) critical
  have big := Nat.mul_le_mul_left q gap
  have sq := Nat.mul_le_mul gap gap
  have mul := Nat.mul_le_mul_right r gap
  rw [Nat.mul_sub,Nat.mul_one] at positive
  simp only [Nat.mul_sub,Nat.mul_one,Nat.add_mul] at sat
  have bound : h+q+b ≤ r := by omega
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem larger_range (k q t a s excess h r b : ℕ)
    (order : k = t+q) (ports : 2*a+s*(q-1)+excess+b ≤ k)
    (marks : h ≤ a+excess) (rest : t = r+h) (gap : 2 ≤ q)
    (small : s ≤ a) (critical : q+3 ≤ s)
    (cap : k ≤ q*(q+1)*(q+2)) :
    q*(q+2)+b ≤ r ∧ k+b ≤ (q+1)*r ∧
    k*(t+2) + h ≤ h*h+2*s*(q+1)+2*k*r ∧ k ≤ 2*(q+r)*(q+r+1) := by
  have mono := Nat.mul_le_mul_right q critical
  rw [Nat.mul_sub,Nat.mul_one] at ports
  have low : q*(q+2)+b ≤ r := by
    rw [Nat.add_mul] at mono
    rw [Nat.mul_add]
    omega
  have arg : q*(q+3) ≤ q+r := by nlinarith
  have prod := Nat.mul_le_mul arg (Nat.add_le_add_right arg 1)
  have sat := Nat.mul_le_mul_right (q+1) critical
  have room := Nat.mul_le_mul_right (q+1) low
  have bound := Nat.mul_le_mul_right (q+3) cap
  refine ⟨low,?_,?_,?_⟩
  · nlinarith
  · subst k
    subst t
    nlinarith
  · have step := Nat.mul_le_mul_right (q+1) arg
    have last := Nat.mul_le_mul_left (q+r) (Nat.add_le_add_right (Nat.le_add_right q r) 1)
    nlinarith

end OverfullCampaign
#print axioms OverfullCampaign.no_isolated_zero
#print axioms OverfullCampaign.zero_mark_budget
#print axioms OverfullCampaign.larger_range
