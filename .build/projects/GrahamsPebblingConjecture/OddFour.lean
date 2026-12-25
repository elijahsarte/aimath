import TreeOrdinary
import RowExact
import OddDegree
import PentagonTower

namespace Pebbling.OddStock
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V}

theorem stocked_many {k : ℕ} (hk : 2 ≤ k) (t a x y b : ℕ) (total : 4*k ≤ t+a+x+y+b+1)
    (side : 1 ≤ a+b) (near : t = 0 → 1 ≤ a ∧ 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ b) :
    k ≤ t+Row.optimum a x y b := by
  have direct : Row.arm a x + Row.arm b y ≤ Row.optimum a x y b := le_max_left _ _
  have left : Row.across a x y b ≤ Row.optimum a x y b :=
    (le_max_left _ _).trans (le_max_right _ _)
  have right : Row.across b y x a ≤ Row.optimum a x y b :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold Row.across at left right
  have form (u v : ℕ) : Row.arm u v = (2*u+v)/4 := by unfold Row.arm; omega
  simp only [form] at direct left right
  split_ifs at left right <;> omega

theorem reserve_many {k : ℕ} (hk : 2 ≤ k) (f : Row.Frame G r) (D B : Config V)
    (sub : B ≤ D) (mass : (∑ z,B z) = 4) (eq : ceilingMass B = 4)
    (size : 4*k ≤ (∑ z,D z)+1) : Produces G D (pile r k) := by
  have cap (z : V) : B z ≤ 1 := by
    have zero : (∑ z,B z/2) = 0 := by
      have dec := RootTree.mass_decompose B
      unfold pairMass at dec
      omega
    have le := single_le_sum (f := fun w => B w/2) (fun w _ => Nat.zero_le _) (mem_univ z)
    omega
  rcases f with ⟨a,i,j,b,ia,atgt,ij,jb,bt,it,ib,aj,ab,jt,cover⟩
  apply Row.route_bound ia atgt ij jb bt it ib aj ab jt cover
  have all : (univ : Finset V) = {i,j,a,b,r} := by
    ext z
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover z
    tauto
  rw [all] at size mass
  simp only [sum_insert (show i ∉ ({j,a,b,r} : Finset V) by simp [ij.ne,ia.ne,ib,it]),
    sum_insert (show j ∉ ({a,b,r} : Finset V) by simp [aj.symm,jb.ne,jt]),
    sum_insert (show a ∉ ({b,r} : Finset V) by simp [ab,atgt.ne]),
    sum_insert (show b ∉ ({r} : Finset V) by simp [bt.ne]),sum_singleton] at size mass
  have : B r ≤ D r := sub r
  have : B i ≤ D i := sub i
  have : B j ≤ D j := sub j
  have : B a ≤ D a := sub a
  have : B b ≤ D b := sub b
  have := cap r
  have := cap i
  have := cap j
  have := cap a
  have := cap b
  apply stocked_many hk _ _ _ _ _ (by omega) (by omega)
  intro root
  omega

theorem reserve (f : Row.Frame G r) (D B : Config V)
    (sub : B ≤ D) (mass : (∑ z,B z) = 4) (eq : ceilingMass B = 4)
    (size : 7 ≤ ∑ z,D z) : Produces G D (pile r 2) :=
  reserve_many le_rfl f D B sub mass eq (by omega)

def saved (D : Config V) :=
  stock D ≤ ceilingMass D ∨
    stock D = 5 ∧ ∃ B : Config V, B ≤ D ∧ (∑ z,B z) = 4 ∧ ceilingMass B = 4

end Pebbling.OddStock
#print axioms Pebbling.OddStock.reserve
#print axioms Pebbling.OddStock.reserve_many

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t a i j b : V}

theorem sharp_four
    (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (ti : ¬ G.Adj i t) (bi : ¬ G.Adj i b) (ja : ¬ G.Adj a j)
    (ba : ¬ G.Adj a b) (tj : ¬ G.Adj j t)
    (k : ℕ) : ∃ C B : Config V, B ≤ C ∧ (∑ x,B x) = 4 ∧ ceilingMass B = 4 ∧
      (∑ x,C x) = 4*k+6 ∧ ¬ Produces G C (pile t (k+2)) := by
  let B : Config V := fun v => if v = t then 0 else 1
  let C : Config V := fun v => if v = i then 4*k+3 else B v
  have all : (univ : Finset V) = {i,j,a,b,t} := by
    ext x
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover x
    tauto
  have decomp (f : V → ℕ) : (∑ x, f x) = f i+(f j+(f a+(f b+f t))) := by
    rw [all]
    simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset V) by simp [ij.ne,ia.ne,ib,it]),
      sum_insert (show j ∉ ({a,b,t} : Finset V) by simp [aj.symm,jb.ne,jt]),
      sum_insert (show a ∉ ({b,t} : Finset V) by simp [ab,atgt.ne]),
      sum_insert (show b ∉ ({t} : Finset V) by simp [bt.ne]),sum_singleton]
  have sub : B ≤ C := by
    intro v
    change B v ≤ C v
    unfold C B
    split_ifs <;> omega
  refine ⟨C,B,sub,?_⟩
  rw [exact_deliveries ia atgt ij jb bt it ib aj ab jt cover ti bi ja ba tj]
  unfold ceilingMass
  rw [decomp,decomp,decomp]
  simp only [C,B,ia.ne.symm,ib.symm,it.symm,ij.ne.symm,it,jt,atgt.ne,bt.ne,
    ite_true,ite_false,optimum,straight,arm,across]
  simp only [true_and]
  split_ifs <;> omega

end Pebbling.Row
#print axioms Pebbling.Row.sharp_four
