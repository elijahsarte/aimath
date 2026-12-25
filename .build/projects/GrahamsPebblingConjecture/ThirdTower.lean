import PentagonSaving
import ThirdDegree

namespace Pebbling
open Finset SimpleGraph

structure ThirdTower {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph I) [DecidableRel H.Adj] (t : I) (p d : ℕ) : Prop where
  base : ∀ D : Config I, p ≤ ∑ i, D i → Solvable H D t
  degree : ∀ i, d ≤ (univ.filter (H.Adj i)).card
  high : 4*Fintype.card I+d+6 ≤ 4*p

variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p d : ℕ}
    [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]

theorem ThirdTower.step (h : ThirdTower H t p d) (f : Row.Frame G r) :
    let P := 4*p+4*Fintype.card I-(d+5)
    ThirdTower (G □ H) (r,t) P (d+2) := by
  have high := h.high
  refine ⟨?_,pentagon_growth f h.degree,?_⟩
  · intro C size
    exact Pentagon.third_degree f h.degree h.base (by omega) C (by omega)
  have limit : d+1 ≤ Fintype.card I := by
    have sub : insert t (univ.filter (H.Adj t)) ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_univ] at le
    exact (Nat.succ_le_succ (h.degree t)).trans le
  rw [Fintype.card_prod,f.order]
  omega

end Pebbling
#print axioms Pebbling.ThirdTower.step
