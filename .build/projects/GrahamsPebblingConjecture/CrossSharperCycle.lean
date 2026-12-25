import CrossSharper
import CrossCycleMatch
namespace Pebbling
open Finset SimpleGraph
variable {I : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I} [DecidableRel H.Adj]
  {t z : I}

theorem CycleMatch.sharper {f : CrossLayers H t z} (m : CycleMatch f)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (back : ∀ a ∈ f.A, (f.B.filter (fun b => H.Adj b a)).card ≤ 2)
    (wide : 9 ≤ f.B.card) (room : 36 ≤ Fintype.card V+2*f.B.card)
    (size : 68 ≤ Fintype.card V+4*f.B.card)
    (C : Config (V × I)) (mass : Fintype.card V*Fintype.card I ≤ ∑ y,C y)
    (r : V) : Solvable (G □ H) C (r,t) := by
  have := card_erase_add_one m.hb
  rw [Nat.mul_comm] at mass
  refine h.sharper large m.interface ?_ ?_ (by omega) (by omega) (by omega) mass
  · apply le_trans _ (show ({m.a,m.d} : Finset I).card ≤ 2 by simp [m.ad])
    apply card_le_card
    intro i hi
    simp only [mem_sdiff] at hi
    tauto
  intro a ha
  exact (card_le_card (filter_subset_filter _ (erase_subset m.b f.B))).trans (back a ha)

section
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

theorem CrossFamily.exact_sharper_cycle [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (roots : ∀ t, RootCodegree H t 2 ∨ ∃ (z : I) (f : CrossLayers H t z),
      Nonempty (CycleMatch f) ∧
      (∀ a ∈ f.A, (f.B.filter (fun b => H.Adj b a)).card ≤ 2) ∧
      9 ≤ f.B.card ∧ 36 ≤ Fintype.card V+2*f.B.card ∧
      68 ≤ Fintype.card V+4*f.B.card) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  constructor
  · intro C mass ⟨r,t⟩
    rcases roots t with deg | ⟨z,f,⟨m⟩,back,wide,room,size⟩
    · rw [Nat.mul_comm] at mass
      have b := h.oddBoundEight large r
      exact two_ways_product b.one b.two deg.ways C mass
    exact m.sharper h large back wide room size C mass r
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

end
end Pebbling
#print axioms Pebbling.CycleMatch.sharper
#print axioms Pebbling.CrossFamily.exact_sharper_cycle
