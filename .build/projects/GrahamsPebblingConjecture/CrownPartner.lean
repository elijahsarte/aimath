import CrownStep
namespace Pebbling
open SimpleGraph Finset
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ}

theorem crown_partner (large : 4 ≤ Fintype.card I) (t : Bool × I) :
    OddPartner (crown I) t (Fintype.card (Bool × I)) := by
  generalize eq : Fintype.card I = n at large
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases four : n = 4
    · let e := Fintype.equivOfCardEq (α := Bool × Bool) (β := I) (by simp [eq,four])
      let f : crown (Bool × Bool) →g crown I := {
        toFun := fun z => (z.1,e z.2)
        map_rel' := fun a => ⟨a.1,fun b => a.2 (e.injective b)⟩ }
      have bij : Function.Bijective f := by
        constructor
        · rintro ⟨a,i⟩ ⟨b,j⟩ d
          change (a,e i) = (b,e j) at d
          exact Prod.ext (Prod.mk.inj d).1 (e.injective (Prod.mk.inj d).2)
        rintro ⟨a,i⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        exact ⟨(a,j),rfl⟩
      obtain ⟨z,rfl⟩ := bij.2 t
      rw [show Fintype.card (Bool × I) = 8 by simp [eq,four]]
      intro base
      exact OddPartner.map (crown_four_partner z) f bij base
    have card : (univ.erase t.2).card + 1 = Fintype.card I := by
      simpa only [card_univ] using card_erase_add_one (mem_univ t.2)
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (univ.erase t.2).card by omega)
    apply crown_step i j ij (by omega) _ t (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm
    have step : Fintype.card ↥(univ.erase i) + 1 = Fintype.card I := by
      simpa only [Fintype.card_coe,card_univ] using card_erase_add_one (mem_univ i)
    intro z
    exact ih _ (by omega : Fintype.card ↥(univ.erase i) < n) z rfl (by omega)

theorem crown_exact (large : 4 ≤ Fintype.card I) :
    HasPebblingNumber (crown I) (2*Fintype.card I) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [← Fintype.card_bool,← Fintype.card_prod]
  constructor
  · intro C big t
    exact (OddPartner.self_bound (crown_partner large t)).one C big
  exact fun _ h => order_le_sufficient h

theorem crown_product (left : 4 ≤ Fintype.card I) (right : 4 ≤ Fintype.card J) :
    HasPebblingNumber (crown I □ crown J) (4*Fintype.card I*Fintype.card J) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hit := OddPartner.exact (G := crown I) (H := crown J) (crown_partner right)
    (fun t => OddPartner.self_bound (crown_partner left t))
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at hit
  rwa [show 4*Fintype.card I*Fintype.card J = 2*Fintype.card I*(2*Fintype.card J) by rw [show (4 : ℕ) = 2*2 by rfl]; ac_rfl]

theorem crown_graham (large : 4 ≤ Fintype.card I)
    (base : ∀ x, OddBound G x p) : Sufficient (G □ crown I) (p*(2*Fintype.card I)) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact OddPartner.graham (crown_partner large) base (crown_exact large)
end Pebbling
#print axioms Pebbling.crown_partner
#print axioms Pebbling.crown_exact
#print axioms Pebbling.crown_product
#print axioms Pebbling.crown_graham
