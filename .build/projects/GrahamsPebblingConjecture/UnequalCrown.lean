import CrownPartner
namespace Pebbling
open Finset SimpleGraph
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev CrownPlus (I J : Type) := (Bool × I) ⊕ J

def extraEdge : CrownPlus I J → CrownPlus I J → Prop
  | .inl x, .inl y => (crown I).Adj x y
  | .inl x, .inr _ => x.1 = true
  | .inr _, .inl x => x.1 = true
  | .inr _, .inr _ => False

def unequalCrown (I J : Type) : SimpleGraph (CrownPlus I J) where
  Adj := extraEdge
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact ⟨Ne.symm h.1,Ne.symm h.2⟩
    all_goals exact h
  loopless := by
    constructor
    rintro (x|x)
    · exact (crown I).loopless.irrefl x
    exact id

theorem extra_core (A : Finset (Bool × I)) (t : Bool × I) (ht : t ∈ A)
    (core : OddPartner ((crown I).induce (A : Set (Bool × I))) ⟨t,ht⟩ (Fintype.card A))
    (via : BranchVia (unequalCrown I J) (.inl t)
      (A.image (Sum.inl : Bool × I → CrownPlus I J))ᶜ)
    (reach : ∀ z ∉ A.image (Sum.inl : Bool × I → CrownPlus I J),
      ∃ w ∈ A, (unequalCrown I J).Adj z (.inl w)) :
    OddPartner (unequalCrown I J) (.inl t) (Fintype.card (CrownPlus I J)) := by
  let S := A.image (Sum.inl : Bool × I → CrownPlus I J)
  have mem (z) (hz : z ∈ A) : Sum.inl z ∈ S := mem_image.mpr ⟨z,hz,rfl⟩
  let f : (crown I).induce (A : Set (Bool × I)) →g
      (unequalCrown I J).induce (S : Set (CrownPlus I J)) := {
    toFun := fun z => ⟨.inl z.val,mem z.val z.property⟩
    map_rel' := fun e => e }
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ eq => Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq))
    rintro ⟨z,hz⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ⟨⟨w,hw⟩,rfl⟩
  apply OddPartner.extend_order S (mem t ht) via
  · intro z hz
    obtain ⟨w,hw,e⟩ := reach z hz
    exact ⟨.inl w,mem w hw,e⟩
  have size : Fintype.card S = Fintype.card A := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact card_image_of_injective A (show Function.Injective (Sum.inl : Bool × I → CrownPlus I J) from fun _ _ e => Sum.inl.inj e)
  rw [size]
  intro V ft de G r p b
  exact OddPartner.map core f bij b
end Pebbling
#print axioms Pebbling.extra_core
