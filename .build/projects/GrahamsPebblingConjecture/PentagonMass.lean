import LayerValue

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem center_budget {a b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (atgt : H.Adj a t) (bt : H.Adj b t) (ab : a ≠ b)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    (∑ x, C (x,t)) + pairMass (fiberAt C a) + pairMass (fiberAt C b) < p := by
  by_contra! high
  let D := sendLayerPairs C a t
  have val (x : V) (l : I) (ne : l ≠ a) :
      D (x,l) = (if l = t then C (x,a)/2 else 0) + C (x,l) := by
    exact send_layer_value C a t x l ne
  have hit := shift_to_center G D bt bt.ne.symm
  rw [← layer_add] at hit
  have big : p ≤ ∑ x, ((fun x => D (x,b)/2) + fiberAt D t) x := by
    simp only [Pi.add_apply,fiberAt,val _ b ab.symm,val _ t atgt.ne.symm,
      bt.ne,ite_true,ite_false,zero_add,sum_add_distrib]
    unfold pairMass fiberAt at high
    omega
  have done := (base _ big).layer H t
  rw [layer_pile] at done
  exact fail ((sendLayerPairs_produces G H C atgt).trans (hit.trans done))

theorem pentagon_mass {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (fail : ¬ Solvable (G □ H) C (r,t)) :
    4*p+d < layerCost C a + layerCost C b + layerCost C i + layerCost C j +
      pairMass (fiberAt C i) + pairMass (fiberAt C j) := by
  have h := center_budget base atgt bt ab C fail
  have all : (univ : Finset I) = {i,j,a,b,t} := by
    ext x
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    have := cover x
    tauto
  have cost (l : I) : (∑ x, C (x,l)) = pairMass (fiberAt C l) + layerCost C l :=
    RootTree.mass_decompose (fiberAt C l)
  rw [Fintype.sum_prod_type,sum_comm,all] at size
  simp only [sum_insert (show i ∉ ({j,a,b,t} : Finset I) by simp [ij.ne,ia.ne,ib,it]),
    sum_insert (show j ∉ ({a,b,t} : Finset I) by simp [aj.symm,jb.ne,jt]),
    sum_insert (show a ∉ ({b,t} : Finset I) by simp [ab,atgt.ne]),
    sum_insert (show b ∉ ({t} : Finset I) by simp [bt.ne]),sum_singleton] at size
  have ci := cost i
  have cj := cost j
  have ca := cost a
  have cb := cost b
  omega
end Pebbling
#print axioms Pebbling.center_budget
#print axioms Pebbling.pentagon_mass
