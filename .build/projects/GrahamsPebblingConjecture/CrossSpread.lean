import CrossSpacing
namespace Pebbling
open Finset SimpleGraph
variable {I : Type} {H : SimpleGraph I} [DecidableRel H.Adj]

theorem cycle_spread (W X E : Finset I) (sub : E ⊆ X)
    (two : ∀ b ∈ X, 2 ≤ (W.filter (H.Adj b)).card)
    (back : ∀ a ∈ W, (X.filter (fun b => H.Adj b a)).card ≤ 2)
    (apart : ∀ b ∈ E, ∀ d ∈ X, ∀ a ∈ W, H.Adj b a → H.Adj d a → b=d) :
    X.card+E.card ≤ W.card := by
  have point (a : I) (ha : a ∈ W) :
      (X.filter (fun b => H.Adj b a)).card + (E.filter (fun b => H.Adj b a)).card ≤ 2 := by
    by_cases non : (E.filter (fun b => H.Adj b a)).Nonempty
    · obtain ⟨b,hb⟩ := non
      obtain ⟨he,ba⟩ := mem_filter.mp hb
      have one : (X.filter (fun d => H.Adj d a)).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        exact (apart b he i (mem_filter.mp hi).1 a ha ba (mem_filter.mp hi).2).symm.trans
          (apart b he j (mem_filter.mp hj).1 a ha ba (mem_filter.mp hj).2)
      have le := card_le_card (filter_subset_filter (fun b => H.Adj b a) sub)
      omega
    rw [not_nonempty_iff_eq_empty.mp non,card_empty,add_zero]
    exact back a ha
  have hi := sum_le_sum point
  have lo := sum_le_sum (s := X) two
  have extra := sum_le_sum (s := E) (fun i hi => two i (sub hi))
  simp only [sum_add_distrib,card_filter,sum_const,smul_eq_mul] at hi lo extra
  rw [sum_comm] at lo extra
  omega
end Pebbling
#print axioms Pebbling.cycle_spread
