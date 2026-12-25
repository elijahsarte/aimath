import CrossCorner
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}
    {t z : I} {r : V} {C : Config (V × I)}

theorem cycle_credit_full (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (bad : ¬ Solvable (G □ H) C (r,t)) {k : ℕ}
    (go : Produces G (fiberAt C z) (pile r k)) :
    ∃ c : Config I, ¬ Solvable H c t ∧ c z = k ∧
    ∀ i, i ≠ z → (Fintype.card V ≤ (∑ x,C (x,i)) → 1 ≤ c i) ∧
      (Fintype.card V < layerCost C i → 2 ≤ c i) := by
  let c : Config I := fun i => if i=z then k else
    if Fintype.card V < layerCost C i then 2 else
    if Fintype.card V ≤ (∑ x,C (x,i)) then 1 else 0
  refine ⟨c,?_,by simp [c],?_⟩
  · intro win
    apply bad
    apply independent_fiber_delivery C c _ win
    intro i
    change Produces G (fiberAt C i) (pile r (c i))
    unfold c
    split
    · next e => subst i; exact go
    split
    · next big => exact h.oddEight large r _ big
    split
    · next big => exact h.sufficient large _ big r
    exact Produces.of_le (by intro x; simp [pile])
  intro i ne
  simp only [c,ne,ite_false]
  split_ifs <;> omega

end Pebbling
#print axioms Pebbling.cycle_credit_full
