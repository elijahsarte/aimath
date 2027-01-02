import PentagonMass
import LayerValue
import LateralSingle

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem feed_center {a j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (atgt : H.Adj a t) (jb : H.Adj j b) (bt : H.Adj b t)
    (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    2*((∑ x, C (x,t)) + pairMass (fiberAt C a)) +
      (∑ x, C (x,b)) + pairMass (fiberAt C j) + 2 ≤ 3*p := by
  let D := sendLayerPairs C j b
  have bad : ¬ Solvable (G □ H) D (r,t) :=
    fun h => fail ((sendLayerPairs_produces G H C jb).trans h)
  have center := center_budget base atgt bt ab D bad
  have eq (x) : D (x,t) = C (x,t) := by
    simpa only [bt.ne.symm,ite_false,zero_add] using send_layer_value C j b x t jt.symm
  have ea : fiberAt D a = fiberAt C a := by
    ext x
    simpa only [ab,ite_false,zero_add] using send_layer_value C j b x a aj
  simp only [eq,ea] at center
  have eb : (∑ x, fiberAt D b x) = pairMass (fiberAt C j) + ∑ x, C (x,b) := by
    simp only [fiberAt,D,send_layer_value C j b _ b jb.ne.symm,ite_true,sum_add_distrib]
    rfl
  have mass := RootTree.mass_decompose (fiberAt D b)
  have lim := expensive_pair_mass (fiberAt D b)
  have n := order_le_rooted_sufficient r base
  omega

omit [Fintype I] in
theorem feed_alternative {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t))
    (far : 2*p < layerCost C i + layerCost C j) :
    (layerCost C i + layerCost C j + (∑ x, C (x,a)) ≤ 3*p ∧
      (p < layerCost C j → (∑ x, C (x,i)) + 2*(∑ x, C (x,a)) < 3*p)) ∨
    (∑ x, C (x,i)) + layerCost C j + 2*(∑ x, C (x,a)) ≤ 4*p := by
  let k := p - ∑ x, C (x,a)
  have enough : p ≤ (∑ x, C (x,a)) + k := by unfold k; omega
  by_cases h : k ≤ pairMass (fiberAt C i)
  · have cap : layerCost C i + layerCost C j ≤ 2*p+k := by
      by_contra! rich
      exact fail (lateral_reserve base two ia atgt ij aj C k h enough rich)
    left
    refine ⟨by unfold k at *; omega,?_⟩
    intro heavy
    by_contra! rich
    exact fail (lateral_single base two ia atgt ij aj C k h enough
      (by unfold k at *; omega) heavy)
  right
  by_contra! high
  have n := order_le_rooted_sufficient r base
  have xj : layerCost C j ≤ pairMass (fiberAt C j) + Fintype.card V :=
    expensive_pair_mass (fiberAt C j)
  exact fail (lateral_top_up base two ia atgt ij aj C k (by omega)
    (by unfold k at *; omega) enough (by unfold k at *; omega))

end Pebbling
#print axioms Pebbling.feed_center
#print axioms Pebbling.feed_alternative
