import RowCascade
import GatewayCharge

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem gain_ceiling {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    layerCost C i+layerCost C a+(∑ z, Row.gain (C (z,i)) (C (z,j))) ≤ 2*p := by
  let D := fiberAt C i
  let Q := fun x => C (x,j)/2
  let A := fiberAt C a
  let B := layer i (D+Q)+layer a A
  have move : Produces (G □ H) C B := by
    have step (x : V) : (G □ H).Adj (x,j) (x,i) := boxProd_adj_right.mpr ij.symm
    have send : Produces (G □ H) (layer j (Q+Q)) (layer i Q) := by
      have out := Produces.sum univ _ _ fun x _ => Produces.pairs (step x) (Q x)
      have src : (∑ x, pile (x,j) (2*Q x)) = layer j (Q+Q) := by
        ext ⟨y,l⟩
        by_cases h : l = j <;> simp [Finset.sum_apply,pile,layer,h,two_mul]
      have dst : (∑ x, pile (x,i) (Q x)) = layer i Q := by
        ext ⟨y,l⟩
        by_cases h : l = i <;> simp [Finset.sum_apply,pile,layer,h]
      rwa [src,dst] at out
    unfold B
    rw [layer_add]
    apply (Produces.of_le _).trans (((Produces.of_le le_rfl).add send).add (Produces.of_le le_rfl))
    rintro ⟨x,l⟩
    by_cases e : l = i
    · simp [layer,e,ia.ne,ij.ne,D,fiberAt]
    by_cases g : l = j
    · simp [layer,g,ij.ne.symm,aj.symm,Q]; omega
    by_cases h : l = a <;> simp [layer,e,g,h,A,fiberAt,ia.ne.symm,aj]
  have limit := gateway_charge base two B (fun h => fail (move.trans h)) ia atgt
  have ca : layerCost B a = layerCost C a := by simp [layerCost,B,layer,ia.ne.symm,A,fiberAt]
  have ci : layerCost B i = layerCost C i + ∑ z, Row.gain (C (z,i)) (C (z,j)) := by
    unfold layerCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp [B,layer,ia.ne,D,Q,fiberAt,Row.gain]
    omega
  rw [ca,ci] at limit
  omega

end Pebbling
#print axioms Pebbling.gain_ceiling
