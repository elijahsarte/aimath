import CrossShortCycle

namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]

theorem CrossFamily.exact_cyclic [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (roots : ∀ t, RootCodegree H t 2 ∨ ∃ (z : I) (f : CrossLayers H t z),
      Nonempty (CycleMatch f) ∧
      (∀ a ∈ f.A, (f.B.filter (fun b => H.Adj b a)).card ≤ 2) ∧
      11 ≤ f.B.card ∧ 50 ≤ Fintype.card V+2*f.B.card) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  constructor
  · intro C mass ⟨r,t⟩
    rcases roots t with deg | ⟨z,f,⟨m⟩,back,wide,room⟩
    · rw [Nat.mul_comm] at mass
      have b := h.oddBoundEight large r
      exact two_ways_product b.one b.two deg.ways C mass
    exact m.short h large back wide room C mass r
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

end Pebbling
#print axioms Pebbling.CrossFamily.exact_cyclic
