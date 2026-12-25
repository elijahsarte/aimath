import RadiusBudget
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r i w : V} {p : ℕ} {C : Config V}

theorem radius_small (order : Fintype.card V ≤ p)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (big : p < ceilingMass C) (fail : ¬ Produces G C (pile r 2)) :
    C r = 0 ∧ (∀ i, 2 ≤ C i → ¬ G.Adj i r) ∧
    (∀ i w, 2 ≤ C i → G.Adj i w → G.Adj w r → C w = 0 ∧ p+4 ≤ ∑ z,C z) := by
  have size : p+2 ≤ ∑ z,C z := by
    simpa using empty_budget order big ∅ (by simp)
  have zero : C r = 0 := by
    by_contra h
    apply short_payment base fail (pile r 1) _ (Produces.of_le le_rfl)
    · simp [pile]; omega
    intro z
    by_cases e : z = r
    · subst z; simp [pile]; omega
    simp [pile,e]
  refine ⟨zero,?_,?_⟩
  · intro i hi edge
    apply short_payment base fail _ _ (Produces.move edge)
    · simpa [pile] using size
    intro z
    by_cases e : z = i <;> simp [pile,e,hi]
  intro i w hi a b
  have room : p+3 ≤ ∑ z,C z := by
    have h := empty_budget order big {r} (by simpa using zero)
    rw [card_singleton] at h
    omega
  have free : C w = 0 := by
    by_contra h
    have first := (Produces.move a).add (Produces.of_le (le_refl (pile w 1)))
    rw [RootTree.join_pile] at first
    apply short_payment base fail _ _ (first.trans (Produces.move b))
    · simpa [pile,Pi.add_apply,sum_add_distrib] using room
    intro z
    by_cases e : z = i
    · subst z; simp [pile,a.ne,hi]
    by_cases g : z = w
    · subst z; simp [pile,a.ne.symm]; omega
    simp [pile,e,g]
  refine ⟨free,?_⟩
  have budget := empty_budget order big {w,r} (by simp [free,zero])
  simpa [b.ne] using budget

end Pebbling
#print axioms Pebbling.radius_small
