import ExteriorNecessary
import RadiusOdd
namespace Pebbling
open Finset SimpleGraph
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {H : SimpleGraph I} {G : SimpleGraph V} {t : I} {r : V} {p : ℕ}

theorem radius_exterior
    (cover : ∀ i, i ≠ r → ¬ G.Adj i r → ∃ w, G.Adj i w ∧ G.Adj w r)
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (test : ExteriorTest H t (forcedExits H t))
    (C : Config (V × I)) (size : Fintype.card I*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) :=
  forced_exterior base (radius_odd cover base) test C size

theorem exterior_base (test : ExteriorTest H t (forcedExits H t))
    (C : Config I) (size : Fintype.card I ≤ ∑ z,C z) : Solvable H C t := by
  let K : SimpleGraph Unit := ⊥
  have base : ∀ D : Config Unit, 1 ≤ ∑ z,D z → Solvable K D () := by
    intro D h
    apply Produces.of_le
    rintro ⟨⟩
    simpa [pile] using h
  let A : Config (Unit × I) := fun z => C z.2
  have sol := radius_exterior (fun i ne => (ne (Subsingleton.elim _ _)).elim)
    base test A (by simpa [A,Fintype.sum_prod_type] using size)
  have project : ∀ ⦃x y : Unit × I⦄, (K □ H).Adj x y →
      x.2 = y.2 ∨ H.Adj x.2 y.2 := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ edge
    exact Or.inr (boxProd_adj_right.mp edge)
  have hit := Produces.map_allowing_collapse Prod.snd project sol
  have same : pushConfig Prod.snd A = C := by
    ext i
    simp [pushConfig,A,Fintype.sum_prod_type,Finset.sum_apply,pile]
  rw [same,push_pile] at hit
  exact hit

end Pebbling
#print axioms Pebbling.radius_exterior
#print axioms Pebbling.exterior_base
