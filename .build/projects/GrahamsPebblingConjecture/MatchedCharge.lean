import RowAsymmetric
import RowCascade

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t a i j b : V}

def fee (A X Y B : ℕ) := if A = 1 ∧ B = 1 ∧
    4*((A+X+Y+B-1)/4)+3 ≤ A+X+Y+B then 1 else 0

theorem fee_bound (A X Y B : ℕ) :
    2*(X/2+Y/2)+3*fee A X Y B ≤
      (X+1)/2+(Y+1)/2+A+B+gain X Y+gain Y X+(arm A X+arm B Y) := by
  have oneway (x y : ℕ) :
      x/2+(y/2+1)/2 ≤ (x+1)/2+gain x y := by unfold gain; omega
  have f := oneway X Y
  have g := oneway Y X
  have half (a i : ℕ) : i/2 ≤ arm a i + (i/2+1)/2 := by unfold arm; omega
  have l := half A X
  have r := half B Y
  unfold fee
  split
  · rename_i h
    obtain ⟨rfl,rfl,big⟩ := h
    by_cases m : X/2%2 = 1
    · have : X/2+1 ≤ arm 1 X + (X/2+1)/2 := by unfold arm; omega
      omega
    by_cases n : Y/2%2 = 1
    · have : Y/2+1 ≤ arm 1 Y + (Y/2+1)/2 := by unfold arm; omega
      omega
    have odd : X%2 = 1 ∨ Y%2 = 1 := by omega
    have eq (x y) (even : y/2%2 ≠ 1) : gain x y = (y/2+1)/2 := by
      unfold gain
      omega
    rw [eq X Y n,eq Y X m]
    omega
  omega

theorem matched_charge (ia : G.Adj i a) (atgt : G.Adj a t)
    (jb : G.Adj j b) (bt : G.Adj b t) (A X Y B : ℕ) :
    ∃ k : ℕ, 2*(X/2+Y/2)+3*fee A X Y B ≤
      (X+1)/2+(Y+1)/2+A+B+gain X Y+gain Y X+k ∧
      Produces G (pile a A + pile i X + (pile b B + pile j Y)) (pile t k) := by
  have both := (short_send ia atgt A X).add (short_send jb bt B Y)
  rw [RootTree.join_pile] at both
  exact ⟨_, fee_bound A X Y B, both⟩

end Pebbling.Row
#print axioms Pebbling.Row.matched_charge

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem row_matched_charge {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    2*(pairMass (fiberAt C i)+pairMass (fiberAt C j))+
      3*(∑ z, Row.fee (C (z,a)) (C (z,i)) (C (z,j)) (C (z,b)))+(∑ z, C (z,t))+1 ≤
      layerCost C i+layerCost C j+(∑ z, C (z,a))+(∑ z, C (z,b))+
      (∑ z, Row.gain (C (z,i)) (C (z,j)))+(∑ z, Row.gain (C (z,j)) (C (z,i)))+p := by
  have step (x : V) {u v : I} (e : H.Adj u v) : (G □ H).Adj (x,u) (x,v) :=
    boxProd_adj_right.mpr e
  choose k lim pay using fun x : V => Row.matched_charge (step x ia) (step x atgt)
    (step x jb) (step x bt) (C (x,a)) (C (x,i)) (C (x,j)) (C (x,b))
  have bound := sum_le_sum (s := univ) fun x _ => lim x
  simp only [sum_add_distrib,← mul_sum] at bound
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
#print axioms Pebbling.row_matched_charge
