import RowPentagon

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t a i j b : V}

theorem asymmetric (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t) (A X Y B : ℕ) :
    ∃ k : ℕ, A+(X+1)/2+Y/2 ≤ 2*k+2 ∧
      Produces G (pile a A + pile i X + (pile b B + pile j Y)) (pile t k) := by
  by_cases direct : A+(X+1)/2+Y/2 ≤ 2*(arm A X + arm B Y)+2
  · have both := (short_send ia atgt A X).add (short_send jb bt B Y)
    rw [RootTree.join_pile] at both
    exact ⟨_,direct,both⟩
  have odd : X%2=1 ∧ A+X/2 = 2*arm A X+1 ∧ B+Y/2 = 2*arm B Y+1 ∧ 2 ≤ Y := by
    unfold arm at *
    omega
  refine ⟨_,?_,cross_send ia atgt ij jb bt A X Y B odd.2.2.2⟩
  obtain ⟨hx,ha,hb,hy⟩ := odd
  have l : arm A (X+1) = arm A X + 1 := by unfold arm; omega
  have h : arm B (Y-2) = arm B Y := by unfold arm; omega
  rw [l,h]
  omega

end Pebbling.Row
#print axioms Pebbling.Row.asymmetric

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem row_asymmetric {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    (∑ x, C (x,a)) + layerCost C i + pairMass (fiberAt C j) +
      2*(∑ x, C (x,t)) + 2 ≤ 2*p+2*Fintype.card V := by
  have step (x : V) {u v : I} (e : H.Adj u v) : (G □ H).Adj (x,u) (x,v) :=
    boxProd_adj_right.mpr e
  choose k lim pay using fun x : V => Row.asymmetric (step x ia) (step x atgt)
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
#print axioms Pebbling.row_asymmetric
