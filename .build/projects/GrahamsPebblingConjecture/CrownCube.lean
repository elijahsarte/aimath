import PartnerRules
namespace Pebbling
open SimpleGraph Finset

def crown (I : Type*) : SimpleGraph (Bool × I) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ e => ⟨Ne.symm e.1,Ne.symm e.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev BitGraph := (⊤ : SimpleGraph Bool)
abbrev ThreeCube := ((BitGraph □ BitGraph) □ BitGraph)

def crownLabel (z : (Bool × Bool) × Bool) :=
  ((z.1.1 ^^ z.1.2) ^^ z.2,(z.1.1 ^^ z.2,z.1.2 ^^ z.2))

def cubeCrown : ThreeCube →g crown (Bool × Bool) where
  toFun := crownLabel
  map_rel' := by
    intro x y e
    have ok : ∀ x y : (Bool × Bool) × Bool,
        ( ((x.1.1 ≠ y.1.1 ∧ x.1.2 = y.1.2) ∨ (x.1.2 ≠ y.1.2 ∧ x.1.1 = y.1.1)) ∧ x.2 = y.2 ∨
          (x.2 ≠ y.2 ∧ x.1 = y.1)) →
          (crownLabel x).1 ≠ (crownLabel y).1 ∧ (crownLabel x).2 ≠ (crownLabel y).2 := by decide
    exact ok x y e

theorem cube_crown_bijective : Function.Bijective cubeCrown := by
  constructor
  · exact (show ∀ x y, crownLabel x = crownLabel y → x = y by decide)
  exact (show ∀ y, ∃ x, crownLabel x = y by decide)

theorem bit_partner (b : Bool) : OddPartner BitGraph b 2 := by
  have h : ExteriorChain 0 BitGraph b := by
    rw [ExteriorChain]
    exact fun i ne no => (no ((top_adj i b).mpr ne)).elim
  rw [← Fintype.card_bool]
  intro V ft de G r p base
  exact h.partner base

theorem crown_four_partner (t : Bool × (Bool × Bool)) :
    OddPartner (crown (Bool × Bool)) t 8 := by
  obtain ⟨⟨⟨a,b⟩,c⟩,rfl⟩ := cube_crown_bijective.2 t
  exact OddPartner.map (OddPartner.product (OddPartner.product (bit_partner a)
    (bit_partner b)) (bit_partner c)) cubeCrown cube_crown_bijective
end Pebbling
#print axioms Pebbling.crown_four_partner
