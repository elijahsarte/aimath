import TwoCliques
namespace Pebbling
open SimpleGraph Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {H : SimpleGraph I}

def flipCovered : Bool × Option J ≃ Bool × Option J :=
  let f : Bool × Option J → Bool × Option J
    | (b, none) => (b, none)
    | (b, some i) => (!b, some i)
  have inv : Function.LeftInverse f f := by
    rintro ⟨b,_|i⟩ <;> cases b <;> rfl
  ⟨f,f,inv,inv⟩

theorem cross_core (large : 3 ≤ Fintype.card J)
    (e : Bool × Option J ≃ I)
    (near : ∀ b i, H.Adj (e (b,none)) (e (b,some i)))
    (cross : ∀ b i j, i ≠ j → H.Adj (e (b,some i)) (e (!b,some j)))
    (t : I) : OddPartner H t (Fintype.card I) := by
  let g := flipCovered.trans e
  let f : crown (Option J) →g H := {
    toFun := g
    map_rel' := by
      rintro ⟨b,x⟩ ⟨c,y⟩ ⟨bc,xy⟩
      change b ≠ c at bc
      change x ≠ y at xy
      have eq : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      cases x with
      | none =>
        cases y with
        | none => exact (xy rfl).elim
        | some j => cases b <;> exact near _ j
      | some i =>
        cases y with
        | none => cases b <;> exact (near _ i).symm
        | some j =>
          have ne : i ≠ j := fun h => xy (congrArg some h)
          cases b <;> exact cross _ i j ne }
  have bound : 4 ≤ Fintype.card (Option J) := by rw [Fintype.card_option]; omega
  rw [← Fintype.card_congr g, ← g.apply_symm_apply t]
  intro V ft de G x p base
  exact OddPartner.map (crown_partner bound (g.symm t)) f g.bijective base
end Pebbling
#print axioms Pebbling.cross_core
