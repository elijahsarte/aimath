import QuarterStock
import QuarterBudget
import QuarterCharge
import BilateralArm
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


theorem pentagon_quarter_bound {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : p ≤ 2*d+1) (price : 6*p+12*Fintype.card V ≤ 35*d+34) :
    Solvable (G □ H) C (r,t) := by
  classical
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
  have row := frame.quarter_stock (rooted_supported base large) base C fail
  change 4*(∑ x, frame.weight (fun z => C (x,z)))+16 ≤ 16*p+12*Fintype.card V+
    (∑ z, Row.quarter (C (z,a)) (C (z,i)) (C (z,j)) (C (z,b))) at row
  simp only [Row.Frame.weight,Row.Frame.off,frame,sum_add_distrib,← mul_sum] at row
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
  have jcap := bilateral_arm_cap base two ia atgt ij jb bt it ib aj ab jt cover C original gap (by omega) fail far
  rw [add_comm (layerCost C i)] at far
  have icap := bilateral_arm_cap base two jb bt ij.symm ia atgt jt aj.symm ib.symm ab.symm it
    rev C original gap (by omega) fail far
  have ci := cost i
  have cj := cost j
  have charge := row_quarter_charge base ia atgt ij jb bt it ib aj ab jt C fail
  have roof := gain_ceiling base two ia atgt ij aj C fail
  have reverse := gain_ceiling base two jb bt ij.symm ib.symm C fail
  have limit := Pentagon.quarter_budget p (Fintype.card V) d
    (∑ z, C (z,a)) (∑ z, C (z,b)) (layerCost C a) (layerCost C b)
    (layerCost C i) (layerCost C j) (pairMass (fiberAt C i)) (pairMass (fiberAt C j))
    (∑ z, C (z,t)) (∑ z, Row.gain (C (z,i)) (C (z,j))) (∑ z, Row.gain (C (z,j)) (C (z,i)))
    (∑ z, Row.quarter (C (z,a)) (C (z,i)) (C (z,j)) (C (z,b))) left right (by omega) (by omega)
    (by omega) (by omega) (by omega) roof reverse (by omega) charge
  exact (Nat.not_lt_of_ge price) limit

end Pebbling
#print axioms Pebbling.pentagon_quarter_bound
