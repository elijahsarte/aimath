import JointStock
import OverlapBudget
import GainCeiling
import ParityCharge
import GainTransfer
import RowMatching
import PentagonFifths
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


set_option maxHeartbeats 500000 in
theorem overlap_arm_cap {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : 9*p ≤ 17*d+10) (large : 1 < Fintype.card V) (mass : 5*p+d ≤ (∑ x, C (x,i))+(∑ x, C (x,j))+(∑ x, C (x,a))+
      (∑ x, C (x,b))+(∑ x, C (x,t)))
    (fail : ¬ Solvable (G □ H) C (r,t))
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
    have gain : 2*d + 3*(∑ x, C (x,a)) + layerCost C i + 2 ≤
        2*Fintype.card V + 2*(∑ x, C (x,b)) + pairMass (fiberAt C j) := by
      have fl := row_asymmetric base ia atgt ij jb bt it ib aj ab jt C fail
      clear h left right ci cb far hi qa ca
      omega
    exfalso
    have eq : layerCost C i + q = p+1 := Nat.add_sub_of_le (Nat.le_succ_of_le (not_lt.mp hi))
    rw [ci] at cap mass
    rw [cj] at mass
    have order := order_le_rooted_sufficient r base
    have stock : q ≤ ∑ z, Row.gain (C (z,i)) (C (z,j)) := by
      have flow := row_cascade base ia atgt ij it aj jt C fail
      clear left right gain cb
      omega
    let f : Row.Frame H t := ⟨a,i,j,b,ia,atgt,ij,jb,bt,it,ib,aj,ab,jt,cover⟩
    have row : 5*p+d+3*(∑ z, C (z,t))+4+layerCost C a ≤
        4*p+3*Fintype.card V+layerCost C b+(∑ z, C (z,a)) := by
      have bound := f.joint_stock (rooted_supported base large) base C fail
      have point := sum_le_sum (s := univ)
        (f := fun z => min (C (z,a)) (C (z,b)) + (C (z,a)+1)/2)
        (g := fun z => (C (z,b)+1)/2 + C (z,a))
        (fun z _ => by omega)
      rw [sum_add_distrib,sum_add_distrib] at point
      simp only [Row.Frame.weight,Row.Frame.off,Row.Frame.joint,f,sum_add_distrib,← mul_sum] at bound
      unfold layerCost
      clear left right gain h cap hot hi ca cb stock eq qa far
      omega
    have charge := row_parity_charge base ia atgt ij jb bt it ib aj ab jt C fail
    have roof := gain_ceiling base two ia atgt ij aj C fail
    obtain ⟨small,rich⟩ := Pentagon.overlap_budget p (Fintype.card V) d q
      (∑ z, C (z,a)) (∑ z, C (z,b)) (layerCost C a) (layerCost C b)
      (layerCost C i) (layerCost C j) (pairMass (fiberAt C i)) (pairMass (fiberAt C j))
      (∑ z, C (z,t)) (∑ z, Row.gain (C (z,i)) (C (z,j)))
      order gap eq qa (by omega) (by omega) far (by omega) gain (by omega)
      row (gateway_charge base two C fail jb bt) roof charge
    exact fail (gain_transfer base two ij jb bt ib C q (p - ∑ x, C (x,b))
      (by omega) stock small (by omega) (by omega))
  exact h

end Pebbling
#print axioms Pebbling.overlap_arm_cap
