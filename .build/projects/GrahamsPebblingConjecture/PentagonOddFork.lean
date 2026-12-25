import OddBridge
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}
open OddArm
theorem pentagon_odd_fraction (f : Row.Frame H t)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) {e : ℕ} (positive : 1 ≤ e)
    (price : 4*Fintype.card V ≤ 3*p+3*e+2)
    (size : 5*p+e < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  rcases f with ⟨a,i,j,b,ia,atgt,ij,jb,bt,it,ib,aj,ab,jt,cover⟩
  let D := fiberAt C
  by_cases big : p < ceilingMass (D t)
  · have done := (two _ big).layer H t
    rw [layer_pile] at done
    refine (Produces.of_le ?_).trans done
    rintro ⟨x,l⟩
    by_cases h : l = t <;> simp [layer,D,fiberAt,h]
  have all : (univ : Finset I) = {i,j,a,b,t} := by
    ext x
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover x
    tauto
  unfold ceilingMass at size
  rw [Fintype.sum_prod_type,sum_comm,all] at size
  simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset I) by simp [ij.ne,ia.ne,ib,it]),
    sum_insert (show j ∉ ({a,b,t} : Finset I) by simp [aj.symm,jb.ne,jt]),
    sum_insert (show a ∉ ({b,t} : Finset I) by simp [ab,atgt.ne]),
    sum_insert (show b ∉ ({t} : Finset I) by simp [bt.ne]),sum_singleton] at size
  change 5*p+e < ceilingMass (D i)+(ceilingMass (D j)+(ceilingMass (D a)+
    (ceilingMass (D b)+ceilingMass (D t)))) at size
  have stock : branch a i (D a) (D i)+branch b j (D b) (D j)+layer t (D t) ≤ C := by
    rintro ⟨x,l⟩
    rcases cover l with rfl|rfl|rfl|rfl|rfl <;>
      simp [branch,D,layer,fiberAt,it,it.symm,ib,ib.symm,aj,aj.symm,ia.ne,ia.ne.symm,
        jt,jt.symm,jb.ne,jb.ne.symm,ab,ab.symm,ij.ne,ij.ne.symm,atgt.ne,atgt.ne.symm,
        bt.ne,bt.ne.symm]
  let d := p-ceilingMass (D t)
  have small : ceilingMass (D t) ≤ ∑ z, D t z :=
    sum_le_sum fun z _ => by omega
  have need : p ≤ (∑ z, D t z)+d := by unfold d; omega
  have room : d ≤ p := Nat.sub_le _ _
  refine (Produces.of_le stock).trans ?_
  by_cases right : ceilingMass (D j)+ceilingMass (D b) ≤ 2*p
  · exact OddArm.fork base two ia atgt ij jb bt _ _ _ _ _ d e price positive room need
      (by unfold d; omega) right
  by_cases left : ceilingMass (D i)+ceilingMass (D a) ≤ 2*p
  · rw [add_comm (branch a i _ _)]
    exact OddArm.fork base two jb bt ij.symm ia atgt _ _ _ _ _ d e price positive room need
      (by unfold d; omega) left
  have pay := (finish base two ia atgt (D a) (D i) (by omega)).add
    (finish base two jb bt (D b) (D j) (by omega))
  rw [RootTree.join_pile] at pay
  refine (Produces.of_le ?_).trans pay
  intro z
  simp only [Pi.add_apply]
  omega

end Pebbling
#print axioms Pebbling.pentagon_odd_fraction
