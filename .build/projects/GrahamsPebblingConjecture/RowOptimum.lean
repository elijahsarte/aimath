import RowPentagon

namespace Pebbling.Row
open SimpleGraph

def straight (A X Y B : ℕ) := arm A X + arm B Y

def across (A X Y B : ℕ) :=
  if 2 ≤ X then arm A (X-2) + arm B (Y+1) else 0

def optimum (A X Y B : ℕ) :=
  max (straight A X Y B) (max (across A X Y B) (across B Y X A))

theorem optimum_symm (A X Y B : ℕ) : optimum B Y X A = optimum A X Y B := by
  unfold optimum straight
  rw [add_comm,max_comm (across B Y X A)]

theorem one_way (A X Y B m n k r : ℕ)
    (l : 4*m+2*k+3*r ≤ 2*A+X)
    (h : 4*n ≤ 2*B+Y+k)
    (avail : 2*k ≤ X+r) :
    m+n ≤ optimum A X Y B := by
  have form (a i : ℕ) : arm a i = (2*a+i)/4 := by unfold arm; omega
  by_cases even : k%2 = 0
  · apply le_trans _ (le_max_left _ _)
    unfold straight
    rw [form,form]
    omega
  by_cases enough : 2 ≤ X
  · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    unfold across
    simp only [enough,ite_true,form]
    omega
  apply le_trans _ (le_max_left _ _)
  unfold straight
  rw [form,form]
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t a i j b : V}

theorem optimum_attained (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t) (A X Y B : ℕ) :
    Produces G (pile a A + pile i X + (pile b B + pile j Y))
      (pile t (optimum A X Y B)) := by
  have direct := (short_send ia atgt A X).add (short_send jb bt B Y)
  rw [RootTree.join_pile] at direct
  by_cases eq : optimum A X Y B = straight A X Y B
  · rw [eq]; exact direct
  by_cases h : across A X Y B ≤ across B Y X A
  · have big : 2 ≤ Y := by
      by_contra! small
      have zero : across B Y X A = 0 := by simp [across,show ¬ 2 ≤ Y by omega]
      unfold optimum at eq
      omega
    have val : optimum A X Y B = across B Y X A := by unfold optimum at *; omega
    rw [val,across,ite_eq_left big,add_comm (arm B (Y-2))]
    exact cross_send ia atgt ij jb bt A X Y B big
  have big : 2 ≤ X := by
    by_contra! small
    simp [across,show ¬ 2 ≤ X by omega] at h
  have val : optimum A X Y B = across A X Y B := by unfold optimum at *; omega
  rw [val,across,ite_eq_left big,add_comm (arm A (X-2)),add_comm (pile a A + pile i X)]
  exact cross_send jb bt ij.symm ia atgt B Y X A big

end Pebbling.Row
#print axioms Pebbling.Row.optimum_attained
