import TreeQuota
import PrismDemand

namespace Pebbling.TreeQuota
open Finset

theorem combine {I : Type*} [DecidableEq I] (s bad : Finset I)
    (sub : bad ⊆ s) (branch : 2 ≤ s.card)
    (A k : ℕ) (scale : 8 ≤ A) (δ q : I → ℕ)
    (bound : ∀ i ∈ s, δ i ≤ q i * A)
    (exceptional : ∀ i ∈ bad, δ i + (A-1) = q i * A)
    (total : k*A < ∑ i ∈ s, δ i) :
    k+1 + (bad.card+1)/2 ≤ ∑ i ∈ s, q i ∨
    (bad.card = 1 ∧ (∑ i ∈ s, q i) = k+1 ∧
      ∃ j ∈ s, j ∉ bad ∧ δ j = q j * A) := by
  let loss := fun i => q i * A - δ i
  have balance : (∑ i ∈ s, δ i) + (∑ i ∈ s, loss i) = (∑ i ∈ s, q i) * A := by
    rw [← sum_add_distrib,sum_mul]
    exact sum_congr rfl fun i hi => Nat.add_sub_of_le (bound i hi)
  have eq : (∑ i ∈ bad, loss i) = bad.card * (A-1) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by
      have := exceptional i hi
      unfold loss
      omega
  rw [← sum_sdiff (f := loss) sub,eq] at balance
  have budget : k*A + bad.card*(A-1) + (∑ i ∈ s \ bad, loss i) < (∑ i ∈ s, q i)*A := by
    omega
  by_cases ht : 2 ≤ bad.card
  · exact Or.inl (many _ _ _ _ scale ht (by omega))
  have size : k < ∑ i ∈ s, q i := by
    by_contra! h
    have := Nat.mul_le_mul_right A h
    omega
  by_cases enough : k+1 + (bad.card+1)/2 ≤ ∑ i ∈ s, q i
  · exact Or.inl enough
  have one : bad.card = 1 := by omega
  rw [one,one_mul] at budget
  obtain ⟨zero,count⟩ := unique _ _ _ _ scale budget (by omega)
  have nonempty : 0 < (s \ bad).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨j,hj⟩ := card_pos.mp nonempty
  obtain ⟨js,jb⟩ := mem_sdiff.mp hj
  have atj := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (loss i))).mp zero j hj
  refine Or.inr ⟨one,count,j,js,jb,?_⟩
  have := bound j js
  unfold loss at atj
  omega

end Pebbling.TreeQuota
#print axioms Pebbling.TreeQuota.combine
