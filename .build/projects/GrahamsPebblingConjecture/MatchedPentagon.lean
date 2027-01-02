import RowMatching
import PentagonFifths
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


set_option maxHeartbeats 500000 in
theorem match_arm_cap {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : 4*p ≤ 7*d+5) (extra : 8*p ≤ 15*d+7) (fail : ¬ Solvable (G □ H) C (r,t))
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
    have qs : 2*q+3*d+1 ≤ 2*p := by omega
    have upper : (∑ x, C (x,b)) + d < p := by omega
    have gain : p + 5*d + 2*q + 3 ≤ 2*Fintype.card V + 2*(∑ x, C (x,b)) + pairMass (fiberAt C j) := by
      have fl := row_asymmetric base ia atgt ij jb bt it ib aj ab jt C fail
      have n := order_le_rooted_sufficient r base
      have eq : layerCost C i + q = p+1 := Nat.add_sub_of_le (Nat.le_succ_of_le (not_lt.mp hi))
      clear h left right ci cb far hi upper qs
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
    have supply : Fintype.card V+2*q ≤ pairMass (fiberAt C j) := by
      clear h cap ca ci cb left right
      omega
    have plenty : p+2*q ≤ pairMass (fiberAt C j) := by omega
    have rich : 3*p+4*q ≤ (∑ x, C (x,j)) + 2*(∑ x, C (x,b)) := by
      clear h cap ca ci cb left right
      omega
    exact fail (quad_order_transfer base two ij jb bt ib C q (p - ∑ x, C (x,b))
      (by unfold q; omega) supply (by omega) (by omega) (by omega))
  exact h

theorem pentagon_matching {K : Type*} [Fintype K] {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (e : K × Bool ≃ V) (edges : ∀ k, G.Adj (e (k,true)) (e (k,false)))
    (gap : 4*p ≤ 7*d+5) :
    Solvable (G □ H) C (r,t) := by
  classical
  have n := order_le_rooted_sufficient r base
  by_cases old : p+2*Fintype.card V ≤ 5*d+4
  · exact pentagon_fifths base two ia atgt ij jb bt it ib aj ab jt cover C size old
  have extra : 8*p ≤ 15*d+7 := by
    by_cases sm : d ≤ 2
    · have h : d=0 ∨ d=1 ∨ d=2 := by omega
      rcases h with h|h|h <;> omega
    omega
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
  have row := frame.matched_stock e edges base C fail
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
  have jcap := match_arm_cap base two ia atgt ij jb bt it ib aj ab jt cover C original gap extra fail far
  rw [add_comm (layerCost C i)] at far
  have icap := match_arm_cap base two jb bt ij.symm ia atgt jt aj.symm ib.symm ab.symm it
    rev C original gap extra fail far
  have arms : 3*d+2 ≤ p + ∑ x, C (x,t) := by
    clear row far
    omega
  have gateway : 2*d+1 + (∑ x, C (x,a)) + (∑ x, C (x,b)) ≤ p + ∑ x, C (x,t) := by
    clear row arms left right
    omega
  clear jcap icap far left right ca cb
  omega

end Pebbling
#print axioms Pebbling.match_arm_cap
#print axioms Pebbling.pentagon_matching
