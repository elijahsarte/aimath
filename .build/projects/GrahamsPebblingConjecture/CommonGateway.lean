import OddClique
import PrismCenter

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I}

theorem common_gateway {i j u : I} (ne : i ≠ j)
    (ei : H.Adj i u) (ej : H.Adj j u) (last : H.Adj u t)
    (C : Config (V × I))
    (hi : Produces G (fiberAt C i) (pile r 2))
    (hj : Produces G (fiberAt C j) (pile r 2)) :
    Solvable (G □ H) C (r,t) := by
  have a := hi.layer H i
  have b := hj.layer H j
  rw [layer_pile] at a b
  have first := a.trans (Produces.move (w := (r,u)) (boxProd_adj_right.mpr ei))
  have second := b.trans (Produces.move (w := (r,u)) (boxProd_adj_right.mpr ej))
  have both := first.add second
  have eq : pile (r,u) 1 + pile (r,u) 1 = pile (r,u) 2 := by
    ext z
    by_cases hz : z = (r,u) <;> simp [pile,hz]
  rw [eq] at both
  exact ((Produces.of_le (distinct_supply C ne)).trans both).trans
    (Produces.move (boxProd_adj_right.mpr last))

variable [Fintype V] [Fintype I] {p : ℕ}

omit [Fintype I] in
theorem unique_expensive_donor
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (gateway : ∀ i j, i ≠ t → j ≠ t → i ≠ j → ¬ H.Adj i t → ¬ H.Adj j t →
      ∃ u, H.Adj i u ∧ H.Adj j u ∧ H.Adj u t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t))
    {i j : I} (it : i ≠ t) (jt : j ≠ t)
    (hi : p < ceilingMass (fiberAt C i)) (hj : p < ceilingMass (fiberAt C j)) :
    i = j := by
  have a := two _ hi
  have b := two _ hj
  by_contra ne
  obtain ⟨u,ei,ej,last⟩ := gateway i j it jt ne
    (fun e => fail (donor_two_on C r e a)) (fun e => fail (donor_two_on C r e b))
  exact fail (common_gateway ne ei ej last C a b)

end Pebbling
#print axioms Pebbling.unique_expensive_donor
