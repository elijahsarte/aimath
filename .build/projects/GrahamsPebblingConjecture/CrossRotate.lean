import CrossPairCycle

namespace Pebbling
open Finset SimpleGraph
variable {I : Type} {H : SimpleGraph I} [DecidableRel H.Adj]

theorem cycle_spread_weighted (W X E : Finset I) (limit : I → ℕ) (sub : E ⊆ X)
    (two : ∀ b ∈ X, 2 ≤ (W.filter (H.Adj b)).card)
    (budget : ∀ a ∈ W, (X.filter fun b => H.Adj b a).card +
      (E.filter fun b => H.Adj b a).card ≤ limit a) :
    2*(X.card+E.card) ≤ ∑ a ∈ W,limit a := by
  have hi := sum_le_sum budget
  have lo := sum_le_sum (s := X) two
  have extra := sum_le_sum (s := E) (fun b hb => two b (sub hb))
  simp only [sum_add_distrib,card_filter,sum_const,smul_eq_mul] at hi lo extra
  rw [sum_comm] at lo extra
  omega

theorem cycle_rotated_budget (b e k low active heavy paid : ℕ)
    (eight : 8 ≤ b) (split : low+active+1 = b)
    (near : active+heavy ≤ paid+1)
    (four : 4 ≤ k → heavy=0 ∧ paid+2 ≥ b ∧ 2*active+2 ≤ b)
    (six : 6 ≤ k → active=0)
    (cost : 18+2*e ≤ max (17+4*k) (7+8*k))
    (enough : k ≤ 4 ∨ (k=5 ∧ e≤10) ∨ (6≤k ∧ e≤13)) :
    e+heavy ≤ low+paid := by
  rcases enough with small | ⟨five,cap⟩ | ⟨high,cap⟩
  · by_cases q : 4 ≤ k
    · obtain ⟨_,_,_⟩ := four q
      omega
    omega
  · obtain ⟨_,_,_⟩ := four (by omega)
    omega
  · have := six high
    obtain ⟨_,_,_⟩ := four (by omega)
    omega

end Pebbling
#print axioms Pebbling.cycle_spread_weighted
#print axioms Pebbling.cycle_rotated_budget
