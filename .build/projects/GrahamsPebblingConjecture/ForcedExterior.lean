import ExteriorCore

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

noncomputable def forcedExits (H : SimpleGraph I) (t : I) : Finset I := by
  classical
  exact univ.filter (fun a => ∃ i, i ≠ t ∧ ¬ H.Adj i t ∧ H.Adj i a ∧ H.Adj a t ∧
    ∀ b, H.Adj i b → H.Adj b t → a = b)

theorem forced_core
    (test : ExteriorTest H t (forcedExits H t))
    : ∃ (S : Finset I) (ht : t ∈ S),
      (∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t) ∧
      (∀ i ∉ S, ∃ j ∈ S, H.Adj i j) ∧ TwoWays (H.induce (S : Set I)) ⟨t,ht⟩ := by
  classical
  apply exterior_core _ test
  intro i ne far no
  obtain ⟨a,e,f⟩ := (test i ne far).1
  by_contra! avoid
  have ha : a ∉ forcedExits H t := fun h => avoid a h e f
  apply ha
  unfold forcedExits
  refine mem_filter.mpr ⟨mem_univ _,i,ne,far,e,f,?_⟩
  intro b x y
  by_contra diff
  exact no ⟨a,b,ha,fun h => avoid b h x y,diff,f.symm,y.symm,e.symm,x.symm⟩

theorem forced_exterior (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (test : ExteriorTest H t (forcedExits H t))
    (C : Config (V × I)) (size : Fintype.card I*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  obtain ⟨S,ht,via,reach,ways⟩ := forced_core test
  exact exterior_product base two S ht via reach ways C size

end Pebbling
#print axioms Pebbling.forced_exterior
#print axioms Pebbling.forced_core
