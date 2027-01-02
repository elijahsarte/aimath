import PentagonGrowth

namespace Pebbling
open Finset SimpleGraph

structure PentagonSlope {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph I) [DecidableRel H.Adj] (t : I) (p d : ℕ) : Prop where
  base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t
  degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card
  high : 8*Fintype.card I+d+2 ≤ 4*p

variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d : ℕ}
    [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]

theorem PentagonSlope.step (h : PentagonSlope H t p d) (f : Row.Frame G r) :
    let P := 4*p+4*Fintype.card I-(d+3)
    PentagonSlope (G □ H) (r,t) P (d+2) ∧
    (∀ C : Config (V × I), P < ceilingMass C → Produces (G □ H) C (pile (r,t) 2)) := by
  obtain ⟨ordinary,odd⟩ := pentagon_affine f h.degree h.base h.high
  refine ⟨⟨ordinary,pentagon_growth f h.degree,?_⟩,odd⟩
  have limit : d+1 ≤ Fintype.card I := by
    have sub : insert t (univ.filter (H.Adj t)) ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_univ] at le
    exact (Nat.succ_le_succ (h.degree t)).trans le
  have high := h.high
  rw [Fintype.card_prod,f.order]
  omega

end Pebbling
#print axioms Pebbling.PentagonSlope.step
