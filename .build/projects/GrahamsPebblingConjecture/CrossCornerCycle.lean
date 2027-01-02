import CrossCornerExact

namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]
    {r u : V} {t z : I}

theorem CycleMatch.corner {f : CrossLayers H t z} (m : CycleMatch f)
    (h : CrossFamily G) (large : 22 ≤ Fintype.card V)
    (left : CrossLayers G r u) (leftWide : 3 ≤ left.A.card)
    (back : ∀ a ∈ f.A, (f.B.filter (fun b => H.Adj b a)).card ≤ 2)
    (wide : 10 ≤ f.B.card)
    (C : Config (V × I)) (mass : Fintype.card V*Fintype.card I ≤ ∑ y,C y) :
    Solvable (G □ H) C (r,t) := by
  have := card_erase_add_one m.hb
  rw [Nat.mul_comm] at mass
  refine h.cornerExact large left leftWide f m.interface ?_ ?_ (by omega) mass
  · apply le_trans _ (show ({m.a,m.d} : Finset I).card ≤ 2 by simp [m.ad])
    apply card_le_card
    intro i hi
    simp only [mem_sdiff] at hi
    tauto
  intro a ha
  exact (card_le_card (filter_subset_filter _ (erase_subset m.b f.B))).trans (back a ha)

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem cross_swap_solve (C : Config (V × I))
    (route : Solvable (H □ G) (fun y => C (y.2,y.1)) (t,r)) :
    Solvable (G □ H) C (r,t) := by
  have moved := route.map (boxProdComm H G).toHom
  have source : pushConfig Prod.swap (fun y : I×V => C (y.2,y.1)) = C := by
    ext ⟨x,i⟩
    simp [pushConfig,pile,Fintype.sum_prod_type,ite_and,Prod.ext_iff]
  change Produces (G □ H) (pushConfig Prod.swap _) (pushConfig Prod.swap (pile (t,r) 1)) at moved
  rw [source,push_pile] at moved
  exact moved

theorem CrossFamily.exact_corner_cycle [Nonempty V] [Nonempty I]
    (large : 22 ≤ Fintype.card V) (largeH : 8 ≤ Fintype.card I)
    (left : ∀ r, RootCodegree G r 2 ∨
      ∃ (u : V) (f : CrossLayers G r u), 3 ≤ f.A.card)
    (right : ∀ t, RootCodegree H t 2 ∨ ∃ (z : I) (f : CrossLayers H t z),
      Nonempty (CycleMatch f) ∧
      (∀ a ∈ f.A, (f.B.filter (fun b => H.Adj b a)).card ≤ 2) ∧ 10 ≤ f.B.card) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  have hg : CrossFamily G := fun r => (left r).imp_right (fun ⟨u,f,_⟩ => ⟨u,⟨f⟩⟩)
  have hh : CrossFamily H := fun t => (right t).imp_right (fun ⟨z,f,_⟩ => ⟨z,⟨f⟩⟩)
  constructor
  · intro C mass ⟨r,t⟩
    rcases left r with dg | ⟨u,lg,wideL⟩
    · apply cross_swap_solve
      have b := hh.oddBoundEight largeH t
      apply two_ways_product b.one b.two dg.ways
      rw [Fintype.sum_prod_type] at mass ⊢
      rw [sum_comm]
      exact mass
    rcases right t with dh | ⟨z,rh,⟨m⟩,back,wideR⟩
    · rw [Nat.mul_comm] at mass
      have b := hg.oddBoundEight (by omega) r
      exact two_ways_product b.one b.two dh.ways C mass
    exact m.corner hg large lg wideL back wideR C mass
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

end Pebbling
#print axioms Pebbling.CycleMatch.corner
#print axioms Pebbling.CrossFamily.exact_corner_cycle
