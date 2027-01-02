import Mathlib.Tactic.Linarith
namespace OverfullCampaign

theorem single_miss_range (k q t s h r b R : ℕ)
    (order : k = t+q) (rest : t = r+h) (gap : 2 ≤ q)
    (critical : q+3 ≤ s) (threshold : R+1 = q*(q+3))
    (low : R+b ≤ r) (cap : k ≤ (q+1)*R) :
    k+b ≤ (q+1)*r ∧ k*(t+2)+h ≤ h*h+2*s*(q+1)+2*k*r ∧
    k ≤ 2*(q+r)*(q+r+1) := by
  have arg : q+R ≤ q+r := by omega
  have prod := Nat.mul_le_mul arg (Nat.add_le_add_right arg 1)
  have sat := Nat.mul_le_mul_right (q+1) critical
  have room := Nat.mul_le_mul_right (q+1) low
  have bound := Nat.mul_le_mul_right (q+3) cap
  have identity := congrArg (fun x : ℕ => R*x) threshold
  have sq := Nat.mul_le_mul_left q gap
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · subst k
    subst t
    nlinarith
  · have step := Nat.mul_le_mul_right (q+1) arg
    have last := Nat.mul_le_mul_left (q+r) (Nat.add_le_add_right (Nat.le_add_right q r) 1)
    nlinarith
end OverfullCampaign
#print axioms OverfullCampaign.single_miss_range
