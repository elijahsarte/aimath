import Mathlib.Tactic.Linarith

namespace OverfullCampaign
theorem private_marks (a s q E P W D C k h r : ℕ)
    (gap : 2 ≤ q) (sat : q+2 ≤ s)
    (marks : P+2*W+D ≤ E)
    (ports : 2*a+s*(q-1)+E+P+C ≤ k)
    (core : h = a+P+W+min C D) (order : k = q+h+r) :
    h+q ≤ r ∧ k ≤ q*r ∧ (h+1)*r+k+r*(r-1) ≤ k*r := by
  have mono := Nat.mul_le_mul_right (q-1) sat
  simp only [Nat.add_mul,Nat.mul_sub,Nat.mul_one] at mono
  rw [Nat.mul_sub,Nat.mul_one] at ports
  have sq := Nat.mul_le_mul_left q gap
  have bound : h+q ≤ r := by omega
  have double := Nat.mul_le_mul_right r gap
  have room : k ≤ q*r := by omega
  refine ⟨bound,room,?_⟩
  have pos : 1 ≤ r := by omega
  have eq : r*(r-1)+r = r*r := by
    simpa using (Nat.mul_add r (r-1) 1).symm.trans
      (congrArg (r * ·) (Nat.sub_add_cancel pos))
  nlinarith

theorem omission_update (n d skipped : ℕ) (pos : 1 ≤ n) (cap : d ≤ n)
    (one : skipped ≤ 1) (none : d = 0 → skipped = 0)
    (full : d = n → skipped = 1) :
    skipped ≤ d ∧ d-skipped ≤ n-1 := by omega
end OverfullCampaign
#print axioms OverfullCampaign.private_marks
#print axioms OverfullCampaign.omission_update
