import FlatBridge
import RowAsymmetric
import QuadOrder
import SoloArm
import PentagonArithmetic
import RowStock
import PentagonThirds
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


set_option maxHeartbeats 500000 in
theorem asymmetric_cap {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : p+2*Fintype.card V ≤ 5*d+4) (fail : ¬ Solvable (G □ H) C (r,t))
    (row : p+d+4 ≤ 4*Fintype.card V)
    (far : 2*p+d < layerCost C i + layerCost C j) :
    (∑ x, C (x,j)) + layerCost C i + 2*(∑ x, C (x,b)) ≤ 4*p := by
  have h := spare_alternative base two jb bt ij.symm ib.symm C fail (by omega)
  rcases h with ⟨h,heavy⟩|h
  · by_cases hi : p < layerCost C i
    · rw [add_right_comm]; exact heavy hi
    clear heavy
    have left := pentagon_ear_cost base two ia atgt ij jb bt it ib aj ab jt cover C size fail
    have right := pentagon_ear_cost base two jb bt ij.symm ia atgt jt aj.symm ib.symm
      ab.symm it (fun x => by have := cover x; tauto) C size fail
    have hot : p < layerCost C j := by omega
    have l := spare_alternative base two ia atgt ij aj C fail (by omega)
    have ca : (∑ x, C (x,a)) = pairMass (fiberAt C a) + layerCost C a :=
      RootTree.mass_decompose (fiberAt C a)
    have cb : (∑ x, C (x,b)) = pairMass (fiberAt C b) + layerCost C b :=
      RootTree.mass_decompose (fiberAt C b)
    have ci : (∑ x, C (x,i)) = pairMass (fiberAt C i) + layerCost C i :=
      RootTree.mass_decompose (fiberAt C i)
    have cj : (∑ x, C (x,j)) = pairMass (fiberAt C j) + layerCost C j :=
      RootTree.mass_decompose (fiberAt C j)
    have cap : (∑ x, C (x,i)) + layerCost C j + 2*(∑ x, C (x,a)) ≤ 4*p :=
      l.elim (fun e => by rw [add_right_comm]; exact e.2 hot) id
    clear l
    let q := p+1-layerCost C i
    have qa : d+q ≤ layerCost C a := by unfold q; omega
    have upper : (∑ x, C (x,b)) + d < p := by omega
    have gain : p + 5*d + 2*q + 3 ≤ 2*Fintype.card V + 2*(∑ x, C (x,b)) + pairMass (fiberAt C j) := by
      have fl := row_asymmetric base ia atgt ij jb bt it ib aj ab jt C fail
      have n := order_le_rooted_sufficient r base
      have eq : layerCost C i + q = p+1 := Nat.add_sub_of_le (Nat.le_succ_of_le (not_lt.mp hi))
      clear h left right ci cb far hi upper
      have all : (univ : Finset I) = {i,j,a,b,t} := by
        ext x
        simp only [mem_univ,true_iff,mem_insert,mem_singleton]
        have := cover x
        tauto
      rw [Fintype.sum_prod_type,sum_comm,all] at size
      simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset I) by simp [ij.ne,ia.ne,ib,it]),
        sum_insert (show j ∉ ({a,b,t} : Finset I) by simp [aj.symm,jb.ne,jt]),
        sum_insert (show a ∉ ({b,t} : Finset I) by simp [ab,atgt.ne]),
        sum_insert (show b ∉ ({t} : Finset I) by simp [bt.ne]),sum_singleton] at size
      have cut : 2*d + 3*(∑ x, C (x,a)) + layerCost C i + 2 ≤
          2*Fintype.card V + 2*(∑ x, C (x,b)) + pairMass (fiberAt C j) := by
        clear eq qa ca
        omega
      clear size fl cap cj
      omega
    exfalso
    have y : p+d+q ≤ layerCost C j := by unfold q; omega
    have y : p+d+q ≤ layerCost C j := by unfold q; omega
    have order := order_le_rooted_sufficient r base
    obtain ⟨supply,extra,test⟩ := Pentagon.replenishment_budget _ _ _ _ _ _ _
      order gap row (by unfold q; omega) upper y gain
    rcases test with big|alone|tiny
    · exact fail (quad_order_transfer base two ij jb bt ib C q (p - ∑ x, C (x,b))
        (by unfold q; omega) supply (by omega) (by omega) (by omega))
    · exact fail (solo_arm base jb bt C (p - ∑ x, C (x,b))
        (by omega) (by omega) (by omega))
    have one : d = 1 := by omega
    have eq : layerCost C i = p := by unfold q at *; omega
    have empty : pairMass (fiberAt C i) = 0 := by omega
    exact fail (flat_bridge base two ia atgt ij jb bt aj C eq empty
      (by omega) (by omega) (by omega))
  exact h

theorem pentagon_fifths {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : p+2*Fintype.card V ≤ 5*d+4) :
    Solvable (G □ H) C (r,t) := by
  classical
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
  have row := row_stock base ia atgt ij jb bt it ib aj ab jt C fail
  have n := order_le_rooted_sufficient r base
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
  have target : p+d+3*(∑ x, C (x,t))+4 ≤ 4*Fintype.card V := by
    clear left right ca cb
    omega
  have bound : p+d+4 ≤ 4*Fintype.card V := by omega
  have jcap := asymmetric_cap base two ia atgt ij jb bt it ib aj ab jt cover C original gap fail bound far
  rw [add_comm (layerCost C i)] at far
  have icap := asymmetric_cap base two jb bt ij.symm ia atgt jt aj.symm ib.symm ab.symm it
    rev C original gap fail bound far
  clear row far
  omega

theorem pentagon_order_fifths {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) (size : 5*p + (p+2*Fintype.card V)/5 ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) :=
  pentagon_fifths base two ia atgt ij jb bt it ib aj ab jt cover C size (by omega)

theorem pentagon_three_fifths {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) (size : 5*p + 3*p/5 ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) :=
  pentagon_fifths base two ia atgt ij jb bt it ib aj ab jt cover C size (by have := order_le_rooted_sufficient r base; omega)

end Pebbling
#print axioms Pebbling.asymmetric_cap
#print axioms Pebbling.pentagon_fifths
#print axioms Pebbling.pentagon_three_fifths
#print axioms Pebbling.pentagon_order_fifths
