import GatewayBudget

namespace Pebbling.Gateway
open Finset

/-- Paying once at a private gateway leaves enough to fill the shared one. -/
theorem two_private (x y a b c : ℕ) (hx : 0 < x) (hy : 0 < y)
    (budget : a+b+c+2 ≤ x+y) :
    (a < x ∧ c ≤ (x-1-a)+(y-1)) ∨
    (b < y ∧ c ≤ (y-1-b)+(x-1)) := by omega

/-- Distinct pair intersections on a triangle. -/
theorem triangle (x y z a b c : ℕ) (budget : a+b+c < x+y+z) :
    a < x ∨ b < y ∨ c < z := by omega

/-- If one pair shares two gateways, charge the excluded donor elsewhere. -/
theorem shared_pair (x y z a b c : ℕ) (budget : a+b+c+2 ≤ x+y+z) :
    c < z ∨ a+b+2 ≤ x+y := by omega

/-- Exact feasibility of splitting a common supply between two sinks. -/
theorem pool (a b x y s : ℕ) :
    (∃ u v, u+v ≤ s ∧ a ≤ x+u ∧ b ≤ y+v) ↔ (a-x)+(b-y) ≤ s := by
  constructor
  · rintro ⟨u,v,e,f,g⟩
    omega
  intro h
  exact ⟨a-x,b-y,h,by omega,by omega⟩

variable {I : Type*} [DecidableEq I]

theorem private_charge (L : Finset I) (g : I → I) (S : Finset I)
    (inside : ∀ i ∈ L, g i ∈ S) (separate : Set.InjOn g L)
    (e d : I → ℕ) (budget : (∑ x ∈ S, d x) < ∑ i ∈ L, e i) :
    ∃ i ∈ L, d (g i) < e i := by
  by_contra! small
  have le := sum_le_sum small
  have sub : L.image g ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact inside i hi
  have h := sum_le_sum_of_subset (f := d) sub
  rw [sum_image separate] at h
  exact (not_le_of_gt budget) (le.trans h)

end Pebbling.Gateway
#print axioms Pebbling.Gateway.private_charge
#print axioms Pebbling.Gateway.shared_pair
#print axioms Pebbling.Gateway.pool
#print axioms Pebbling.Gateway.triangle
#print axioms Pebbling.Gateway.two_private
