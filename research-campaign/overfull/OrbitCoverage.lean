import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.EquivFin

/- OpenAI Codex. Soundness of orbit-based representative checking. -/
namespace OverfullResearch
open MulAction

theorem orbit_coverage {G X R : Type*} [Group G] [MulAction G X]
    [Fintype R] [Fintype G] [∀ g : G, Fintype (fixedBy X g)]
    [Fintype (Quotient (orbitRel G X))]
    (rep : R → X) (P : X → Prop)
    (distinct : ∀ i j, ∀ g : G, g • rep i = rep j → i = j)
    (count : (∑ g : G, Fintype.card (fixedBy X g)) = Fintype.card R * Fintype.card G)
    (verified : ∀ i, P (rep i)) (transport : ∀ g : G, ∀ x, P x → P (g • x)) :
    ∀ x, P x := by
  let f : R → Quotient (orbitRel G X) := fun i => Quotient.mk _ (rep i)
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact h)
    exact (distinct j i g hg).symm
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group] at count
  have size := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G)) count
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size.symm⟩
  intro x
  obtain ⟨i,hi⟩ := bij.2 (Quotient.mk _ x)
  obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact hi.symm)
  rw [← hg]
  exact transport g _ (verified i)

#print axioms orbit_coverage
end OverfullResearch
