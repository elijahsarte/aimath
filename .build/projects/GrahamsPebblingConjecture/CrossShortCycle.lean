import CrossSpaced
import CrossCycleMatch
namespace Pebbling
open Finset SimpleGraph
variable {I : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I} [DecidableRel H.Adj]
  {t z : I}

theorem CycleMatch.short {f : CrossLayers H t z} (m : CycleMatch f)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (back : ∀ a ∈ f.A, (f.B.filter (fun b => H.Adj b a)).card ≤ 2)
    (wide : 11 ≤ f.B.card) (room : 50 ≤ Fintype.card V+2*f.B.card)
    (C : Config (V × I)) (mass : Fintype.card V*Fintype.card I ≤ ∑ y,C y)
    (r : V) : Solvable (G □ H) C (r,t) := by
  have := card_erase_add_one m.hb
  rw [Nat.mul_comm] at mass
  refine h.spaced large m.interface ?_ ?_ (by omega) (by omega) mass
  · apply le_trans _ (show ({m.a,m.d} : Finset I).card ≤ 2 by simp [m.ad])
    apply card_le_card
    intro i hi
    simp only [mem_sdiff] at hi
    tauto
  intro a ha
  exact (card_le_card (filter_subset_filter _ (erase_subset m.b f.B))).trans (back a ha)

end Pebbling
#print axioms Pebbling.CycleMatch.short
