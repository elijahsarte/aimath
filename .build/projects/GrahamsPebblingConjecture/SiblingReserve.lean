import PrismDemand

namespace Pebbling
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Preserve one positive excess for a designated donor while paying k blocks. -/
theorem sibling_allocation (e : I → ℕ) (i : I) (hi : 0 < e i) (k p : ℕ)
    (enough : k*p < ∑ j, e j) :
    ∃ q : I → ℕ, (∑ j, q j) = k*p ∧ q i < e i ∧ ∀ j, q j ≤ e j := by
  let stock := fun j => e j - pile i 1 j
  have eq : (∑ j, stock j) + 1 = ∑ j, e j := by
    have one : (∑ j, pile i 1 j) = 1 := by simp [pile]
    rw [← one,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [stock,pile,h]
    omega
  obtain ⟨q,fit,count⟩ := subconfig_of_size stock (k*p) (by omega)
  refine ⟨q,count,?_,fun j => (fit j).trans (Nat.sub_le _ _)⟩
  have le : q i ≤ e i - 1 := by simpa [stock,pile] using fit i
  omega

/-- The pair surplus is independent of which donor was reserved. -/
theorem sibling_spare {B e q u : ℕ} (exceptional : B = q+4)
    (reserved : e = q+1) (other : u ≤ e) : 3 ≤ B-u := by
  omega

end Pebbling
#print axioms Pebbling.sibling_allocation
#print axioms Pebbling.sibling_spare
