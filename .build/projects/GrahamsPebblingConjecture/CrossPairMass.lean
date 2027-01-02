import CrossPairCorner

namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}
  {r u : V} {t z w b a : I} {C : Config (V × I)}

theorem corner_far_mass (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    {k : ℕ} (four : 4 ≤ k) (fuel : Produces G (fiberAt C z) (pile r k))
    (bad : ¬ Solvable (G □ H) C (r,t))
    (zb : H.Adj z b) (ba : H.Adj b a) (at' : H.Adj a t) :
    (∑ x,C (x,b)) ≤ Fintype.card V+3 := by
  obtain ⟨l,hit,cap⟩ := h.route r (fiberAt C b)
  change (∑ x,C (x,b)) ≤ max (Fintype.card V-1+4*l) (7+8*l) at cap
  by_contra! many
  have two : 2 ≤ l := by omega
  apply bad
  apply independent_fiber_delivery C (pile z 4 + pile b 2)
  · intro i
    change Produces G (fiberAt C i) (pile r ((pile z 4 + pile b 2) i))
    by_cases e : i=z
    · subst i
      simp only [Pi.add_apply,pile,ite_true,zb.ne,ite_false,add_zero]
      exact fuel.trans (Produces.of_le (by intro x; by_cases f : x=r <;> simp [pile,f,four]))
    by_cases f : i=b
    · subst i
      simp only [Pi.add_apply,pile,ite_true,zb.ne.symm,ite_false,zero_add]
      exact hit.trans (Produces.of_le (by intro x; by_cases g : x=r <;> simp [pile,g,two]))
    simp only [Pi.add_apply,pile,e,f,ite_false,zero_add]
    exact Produces.of_le (by intro x; simp [pile])
  have pay := (Produces.pairs zb 2).add (Produces.of_le (le_refl (pile b 2)))
  rw [fuel_join] at pay
  exact pay.trans ((Produces.pairs ba 2).trans (Produces.move at'))

omit [Fintype I] in
theorem pair_corner_charge (left : CrossLayers G r u) (wide : 9 ≤ left.A.card)
    (fuel : 40 ≤ C (u,w)) (bad : ¬ Solvable (G □ H) C (r,t))
    (wb : H.Adj w b) (ba : H.Adj b a) (at' : H.Adj a t)
    (near : (∑ x,C (x,a)) < Fintype.card V)
    (far : (∑ x,C (x,b)) ≤ Fintype.card V+3) :
    layerCost C a + layerCost C b + 4 ≤ 2*Fintype.card V := by
  have p := pair_corner_ceiling (fiberAt C a) (fiberAt C b) left.A
    (fun x hx => (pair_corner_block left fuel bad hx wb ba at').symm)
  change 2*(layerCost C a+layerCost C b)+left.A.card ≤
    (∑ x,C (x,a))+(∑ x,C (x,b))+2*Fintype.card V at p
  omega

end Pebbling
#print axioms Pebbling.corner_far_mass
#print axioms Pebbling.pair_corner_charge
