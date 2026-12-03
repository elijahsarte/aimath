module

public import Goodman.Core

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

/-- Odd Lagrange basis on the nodes 1,…,p. This is the product-form
    interpolation underlying Goodman's 1948 extremal construction. -/
def oddBasis (p k : ℕ) (x : ℝ) : ℝ :=
  (x / (k : ℝ)) * ∏ j ∈ (Finset.range p).erase (k-1),
    (x^2 - ((j+1 : ℕ) : ℝ)^2) / ((k : ℝ)^2 - ((j+1 : ℕ) : ℝ)^2)

theorem oddBasis_other (p k j : ℕ) (hj : j < p) (hk : j ≠ k-1) :
    oddBasis p k (↑(j+1) : ℝ) = 0 := by
  have hm : j ∈ (Finset.range p).erase (k-1) :=
    Finset.mem_erase.mpr ⟨hk, Finset.mem_range.mpr hj⟩
  unfold oddBasis
  have hz : (∏ i ∈ (Finset.range p).erase (k-1),
      (((j+1 : ℕ) : ℝ)^2 - ((i+1 : ℕ) : ℝ)^2) /
      ((k : ℝ)^2 - ((i+1 : ℕ) : ℝ)^2)) = 0 := by
    apply Finset.prod_eq_zero hm
    simp
  rw [hz, mul_zero]

theorem oddBasis_at_self (p k : ℕ) (hk : 0 < k) :
    oddBasis p k (k : ℝ) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  unfold oddBasis
  rw [div_self hk0, one_mul]
  apply Finset.prod_eq_one
  intro j hj
  have hne : j ≠ k-1 := (Finset.mem_erase.mp hj).1
  have hnat : k ≠ j+1 := by omega
  have hcast : (k : ℝ) ≠ ((j+1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hpos : 0 < (k : ℝ) + ((j+1 : ℕ) : ℝ) := by positivity
  have hd : (k : ℝ)^2 - ((j+1 : ℕ) : ℝ)^2 ≠ 0 := by
    rw [show (k : ℝ)^2 - ((j+1 : ℕ) : ℝ)^2 =
      ((k : ℝ) - ((j+1 : ℕ) : ℝ)) * ((k : ℝ) + ((j+1 : ℕ) : ℝ)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hcast) (ne_of_gt hpos)
  exact div_self hd

end Goodman

end
end
