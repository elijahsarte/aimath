import OverlapArm
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


theorem pentagon_nine_seventeenths {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : 9*p ≤ 17*d+10) :
    Solvable (G □ H) C (r,t) := by
  classical
  have n := order_le_rooted_sufficient r base
  by_cases small : Fintype.card V ≤ 1
  · exact pentagon_fifths base two ia atgt ij jb bt it ib aj ab jt cover C size (by omega)
  have large : 1 < Fintype.card V := by omega
  by_contra fail
  have left := pentagon_ear_cost base two ia atgt ij jb bt it ib aj ab jt cover C size fail
  have rev (x : I) : x = t ∨ x = b ∨ x = j ∨ x = i ∨ x = a := by
    have := cover x
    tauto
  have right := pentagon_ear_cost base two jb bt ij.symm ia atgt jt aj.symm ib.symm
    ab.symm it rev C size fail
  let S : Finset I := {t,a,b}
  have cut : Sᶜ = {i,j} := by
    ext x
    rcases cover x with rfl|rfl|rfl|rfl|rfl <;>
      simp [S,it,it.symm,ib,ib.symm,aj,aj.symm,ia.ne,ia.ne.symm,
        jt,jt.symm,jb.ne,jb.ne.symm]
  let T : S := ⟨t,by simp [S]⟩
  let g : I → S := fun x => if x = i then ⟨a,by simp [S]⟩ else ⟨b,by simp [S]⟩
  have reach (x) (h : x ∉ S) : H.Adj x (g x).val := by
    have hx := mem_compl.mpr h
    rw [cut,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · simpa [g] using ia
    simpa [g,ij.ne.symm] using jb
  have center (x : S) (ne : x ≠ T) : (H.induce (S : Set I)).Adj x T := by
    have h := x.property
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with e|e|e
    · exact (ne (Subtype.ext e)).elim
    · change H.Adj x.val t; rwa [e]
    change H.Adj x.val t; rwa [e]
  have core (D : Config (V × S)) (big : 3*p ≤ ∑ x, D x) :
      Solvable (G □ H.induce (S : Set I)) D (r,T) := by
    apply centered_product_sufficient G _ r T p center base two D
    have h : S.card = 3 := by simp [S,atgt.ne.symm,bt.ne.symm,ab]
    rwa [Fintype.card_coe,h]
  have far := omitted_layer_cost_of_unsolved G H S g r T C (3*p) (2*p+d)
    (by omega) reach core fail
  rw [cut,sum_pair ij.ne] at far
  let frame : Row.Frame H t := ⟨a,i,j,b,ia,atgt,ij,jb,bt,it,ib,aj,ab,jt,cover⟩
  have row := frame.supported_stock (rooted_supported base large) base C fail
  simp only [Row.Frame.weight,Row.Frame.off,Row.Frame.near,frame,sum_add_distrib,← mul_sum] at row
  have all : (univ : Finset I) = {i,j,a,b,t} := by
    ext x
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover x
    tauto
  have cost (l : I) : (∑ x, C (x,l)) = pairMass (fiberAt C l) + layerCost C l :=
    RootTree.mass_decompose (fiberAt C l)
  have original := size
  rw [Fintype.sum_prod_type,sum_comm,all] at size
  simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset I) by simp [ij.ne,ia.ne,ib,it]),
    sum_insert (show j ∉ ({a,b,t} : Finset I) by simp [aj.symm,jb.ne,jt]),
    sum_insert (show a ∉ ({b,t} : Finset I) by simp [ab,atgt.ne]),
    sum_insert (show b ∉ ({t} : Finset I) by simp [bt.ne]),sum_singleton] at size
  have ca := cost a
  have cb := cost b
  have jcap := overlap_arm_cap base two ia atgt ij jb bt it ib aj ab jt cover C original gap large (by omega) fail far
  rw [add_comm (layerCost C i)] at far
  have icap := overlap_arm_cap base two jb bt ij.symm ia atgt jt aj.symm ib.symm ab.symm it
    rev C original gap large (by omega) fail far
  have arms : 3*d+2 ≤ p + ∑ x, C (x,t) := by
    clear row far
    omega
  have gateway : 2*d+1 + (∑ x, C (x,a)) + (∑ x, C (x,b)) ≤ p + ∑ x, C (x,t) := by
    clear row arms left right
    omega
  clear jcap icap far left right ca cb
  omega

end Pebbling
#print axioms Pebbling.pentagon_nine_seventeenths
