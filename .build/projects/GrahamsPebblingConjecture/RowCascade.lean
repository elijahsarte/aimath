import RowPentagon

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t a i j b : V}

def gain (X Y : ℕ) := (X+Y/2+1)/2 - (X+1)/2

theorem cascade (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (A X Y : ℕ) :
    ∃ k : ℕ, Y/2+2*((A+1)/2) ≤ k+2*gain X Y+A+1 ∧
      Produces G (pile a A + pile i X + pile j Y) (pile t k) := by
  have send := (Produces.of_le (G := G) (show pile j (2*(Y/2)) ≤ pile j Y from by
    intro z; simp [pile]; split <;> omega)).trans (Produces.pairs ij.symm (Y/2))
  have step := (Produces.of_le (le_refl (pile a A + pile i X))).add send
  rw [add_assoc (pile a A) (pile i X) (pile i (Y/2)),RootTree.join_pile] at step
  refine ⟨_,?_,step.trans (short_send ia atgt A (X+Y/2))⟩
  unfold arm gain
  by_cases high : Y/2 ≤ 2*((X+Y/2+1)/2 - (X+1)/2)
  · omega
  have odd : 1 ≤ X := by omega
  have pair : 1 ≤ (X+Y/2)/2 := by omega
  by_cases h : A = 0 <;> omega

end Pebbling.Row
#print axioms Pebbling.Row.cascade

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem row_cascade {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (it : i ≠ t) (aj : a ≠ j) (jt : j ≠ t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    pairMass (fiberAt C j)+2*layerCost C a+(∑ x, C (x,t))+1 ≤
      p+2*(∑ x, Row.gain (C (x,i)) (C (x,j)))+(∑ x, C (x,a))+Fintype.card V := by
  have step (x : V) {u v : I} (e : H.Adj u v) : (G □ H).Adj (x,u) (x,v) :=
    boxProd_adj_right.mpr e
  choose k lim pay using fun x : V => Row.cascade (step x ia) (step x atgt)
    (step x ij) (C (x,a)) (C (x,i)) (C (x,j))
  have bound := sum_le_sum (s := univ) fun x _ => lim x
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at bound
  by_contra! large
  unfold layerCost pairMass fiberAt at large
  have mass : p ≤ ∑ x, (k + fiberAt C t) x := by
    simp only [Pi.add_apply,fiberAt,sum_add_distrib]
    omega
  have done := (base _ mass).layer H t
  rw [layer_add,layer_pile] at done
  have all := Produces.sum univ _ _ fun x _ => pay x
  have out : (∑ x, pile (x,t) (k x)) = layer t k := by
    ext ⟨y,l⟩
    by_cases h : l = t <;> simp [Finset.sum_apply,pile,layer,h]
  rw [out] at all
  have keep := all.add (Produces.of_le (le_refl (layer t (fiberAt C t))))
  apply fail
  apply (Produces.of_le _).trans (keep.trans done)
  rintro ⟨x,l⟩
  simp only [Pi.add_apply,Finset.sum_apply,sum_add_distrib,pile,Prod.mk.injEq,
    layer,fiberAt,ite_and]
  by_cases e : l = i
  · subst l; simp [ia.ne,ij.ne,it]
  by_cases f : l = j
  · subst l; simp [aj.symm,e,jt]
  by_cases g : l = a
  · subst l; simp [e,f,atgt.ne]
  simp [e,f,g]
  split
  · rename_i eq; subst l; exact le_rfl
  exact Nat.zero_le _

end Pebbling
#print axioms Pebbling.row_cascade
