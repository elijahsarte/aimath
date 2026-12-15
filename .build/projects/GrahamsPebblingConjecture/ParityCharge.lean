import RowAsymmetric
import RowCascade

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t a i j b : V}

theorem parity_charge (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t) (A X Y B : ℕ) :
    ∃ k : ℕ, 2*(Y/2)+2*((A+1)/2)+(X+1)/2 ≤ 3+X/2+2*gain X Y+2*k ∧
      Produces G (pile a A + pile i X + (pile b B + pile j Y)) (pile t k) := by
  obtain ⟨k,le,go⟩ := asymmetric ia atgt ij jb bt A X Y B
  refine ⟨k,?_,go⟩
  unfold gain
  by_cases high : 2 ≤ X
  · omega
  have tiny : X = 0 ∨ X = 1 := by omega
  rcases tiny with rfl|rfl <;> omega

end Pebbling.Row
#print axioms Pebbling.Row.parity_charge

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem row_parity_charge {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    2*pairMass (fiberAt C j)+2*layerCost C a+layerCost C i+
      2*(∑ x, C (x,t))+2 ≤ 3*Fintype.card V+pairMass (fiberAt C i)+
        2*(∑ z, Row.gain (C (z,i)) (C (z,j)))+2*p := by
  have step (x : V) {u v : I} (e : H.Adj u v) : (G □ H).Adj (x,u) (x,v) :=
    boxProd_adj_right.mpr e
  choose k lim pay using fun x : V => Row.parity_charge (step x ia) (step x atgt)
    (step x ij) (step x jb) (step x bt) (C (x,a)) (C (x,i)) (C (x,j)) (C (x,b))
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
  · subst l; simp [ia.ne,ij.ne,ib,it]
  by_cases f : l = j
  · subst l; simp [aj.symm,e,jb.ne,jt]
  by_cases g : l = a
  · subst l; simp [e,f,ab,atgt.ne]
  by_cases h : l = b
  · subst l; simp [e,f,g,bt.ne]
  simp [e,f,g,h]
  split
  · rename_i eq; subst l; exact le_rfl
  exact Nat.zero_le _

end Pebbling
#print axioms Pebbling.row_parity_charge
