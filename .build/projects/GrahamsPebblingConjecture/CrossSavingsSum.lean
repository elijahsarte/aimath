import CrossCycleFuel
namespace Pebbling
open Finset
variable {I : Type} [DecidableEq I]

theorem cycle_savings (n : ℕ) (A B : Finset I) (L : I → ℕ) (g : I → I)
    (small : ∀ a ∈ A, L a ≤ n)
    (into : ∀ b ∈ B, g b ∈ A)
    (price : ∀ b ∈ B, L b + L (g b) ≤ 2*n)
    (inj : Set.InjOn g (B.filter fun i => n < L i)) :
    (∑ i ∈ A,L i) + (∑ i ∈ B,L i) + (B.filter fun i => L i < n).card +
      (A.filter fun i => L i < n).card ≤
      A.card*n + B.card*n + (B.filter fun i => n < L i).card := by
  let E := B.filter fun i => n < L i
  let save := fun a => n-(L a+1)
  have sub : E.image g ⊆ A := image_subset_iff.mpr fun i hi => into i (mem_filter.mp hi).1
  have pay := sum_le_sum_of_subset (f := save) sub
  rw [sum_image inj] at pay
  have s := sum_le_sum (s := A) fun i hi =>
    show L i + (if L i < n then 1 else 0) + save i ≤ n by
      have := small i hi
      unfold save
      split <;> omega
  have t := sum_le_sum (s := B) fun i hi =>
    show L i + (if L i < n then 1 else 0) ≤ n +
      (if n < L i then save (g i) else 0) + (if n < L i then 1 else 0) by
      have := price i hi
      unfold save
      split_ifs <;> omega
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at s t
  omega
end Pebbling
#print axioms Pebbling.cycle_savings
