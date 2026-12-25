import ExteriorTransfer

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

def SafePair (H : SimpleGraph I) (t : I) (A : Finset I) (i : I) :=
  ∃ a b, a ∉ A ∧ b ∉ A ∧ a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i

def ExteriorTest (H : SimpleGraph I) (t : I) (A : Finset I) :=
  ∀ i, i ≠ t → ¬ H.Adj i t →
    (∃ w, H.Adj i w ∧ H.Adj w t) ∧
    ((∃ w ∉ A, H.Adj i w ∧ H.Adj w t) ∨
      ∃ j, ¬ H.Adj j t ∧ H.Adj i j ∧ SafePair H t A j)

theorem exterior_core
    (A : Finset I) (test : ExteriorTest H t A)
    (all : ∀ i, i ≠ t → ¬ H.Adj i t → ¬ SafePair H t A i →
      ∃ a ∈ A, H.Adj i a ∧ H.Adj a t)
    : ∃ (S : Finset I) (ht : t ∈ S),
      (∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t) ∧
      (∀ i ∉ S, ∃ j ∈ S, H.Adj i j) ∧ TwoWays (H.induce (S : Set I)) ⟨t,ht⟩ := by
  classical
  let S := univ.filter (fun i => i = t ∨ (H.Adj i t ∧ i ∉ A) ∨
    (¬ H.Adj i t ∧ SafePair H t A i))
  have root : t ∈ S := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have near (a) (e : H.Adj a t) (h : a ∉ A) : a ∈ S :=
    mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨e,h⟩)⟩
  refine ⟨S,root,?_,?_,?_⟩
  · intro i hi far
    have out := mem_compl.mp hi
    have ne : i ≠ t := fun eq => out (eq.symm ▸ root)
    have no : ¬ SafePair H t A i := fun h =>
      out (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨far,h⟩)⟩)
    obtain ⟨a,ha,e,f⟩ := all i ne far no
    refine ⟨a,mem_compl.mpr ?_,e,f⟩
    intro h
    rcases (mem_filter.mp h).2 with eq|h|h
    · exact f.ne eq
    · exact h.2 ha
    exact h.1 f
  · intro i out
    by_cases adj : H.Adj i t
    · exact ⟨t,root,adj⟩
    have ne : i ≠ t := fun eq => out (eq.symm ▸ root)
    rcases (test i ne adj).2 with ⟨w,hw,e,f⟩|⟨j,far,e,safe⟩
    · exact ⟨w,near w f hw,e⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨far,safe⟩)⟩,e⟩
  intro i ne far
  have safe : SafePair H t A i.val := by
    rcases (mem_filter.mp i.property).2 with eq|h|h
    · exact (ne (Subtype.ext eq)).elim
    · exact (far h.1).elim
    exact h.2
  obtain ⟨a,b,ha,hb,d,x,y,u,v⟩ := safe
  exact ⟨⟨a,near a x.symm ha⟩,⟨b,near b y.symm hb⟩,
    fun eq => d (congrArg Subtype.val eq),x,y,u,v⟩

theorem exterior_test_product (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (A : Finset I) (test : ExteriorTest H t A)
    (all : ∀ i, i ≠ t → ¬ H.Adj i t → ¬ SafePair H t A i →
      ∃ a ∈ A, H.Adj i a ∧ H.Adj a t)
    (C : Config (V × I)) (size : Fintype.card I*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  obtain ⟨S,ht,via,reach,ways⟩ := exterior_core A test all
  exact exterior_product base two S ht via reach ways C size

end Pebbling
#print axioms Pebbling.exterior_test_product
#print axioms Pebbling.exterior_core
