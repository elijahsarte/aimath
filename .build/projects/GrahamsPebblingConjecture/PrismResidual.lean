import PrismDemand

namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : V} {p : ℕ}

theorem prism_residual (base : ∀ B : Config V, p ≤ ∑ x, B x → Solvable G B r)
    (A D Q T : Config V) (fit : ∀ x, Q x ≤ D x / 2)
    (fill : ceilingMass A + (∑ x, Q x) = p)
    (total : ceilingMass A + ceilingMass D = 2*p+1)
    (held : T ≤ A + Q) (extra : (∑ x, T x) ≤ pairMass A)
    (fail : ¬ Produces (withClique G Bool) (prismStock A D) (pile (r,false) 2)) :
    ∃ R : Config V, ceilingMass R = p+1 ∧
      (∀ x, R x + 2*Q x = D x) ∧
      ¬ Solvable (withClique G Bool) (prismStock T R) (r,false) := by
  let R := fun x => D x - 2*Q x
  let U := A+Q-T
  have eq (x) : R x + 2*Q x = D x := by have := fit x; unfold R; omega
  have cost : ceilingMass R + (∑ x, Q x) = ceilingMass D := by
    unfold ceilingMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by have := eq x; omega
  refine ⟨R,by omega,eq,?_⟩
  intro hit
  have balance : U + T = A + Q := by
    ext x
    exact Nat.sub_add_cancel (held x)
  have amount : (∑ x, U x) + (∑ x, T x) = (∑ x, A x) + ∑ x, Q x := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => congrFun balance x
  have ma : ceilingMass A + pairMass A = ∑ x, A x := by
    unfold ceilingMass pairMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  have route := (base U (by omega)).layer (⊤ : SimpleGraph Bool) false
  rw [layer_pile] at route
  have send := compress_legal G (layer true (Q+Q)) false
  have dest : compressed (layer true (Q+Q)) false = Q := by
    ext x
    simp [compressed,sent,layer]
    omega
  rw [dest] at send
  have source : layer true (Q+Q) + prismStock A R = prismStock A D := by
    ext ⟨x,b⟩
    cases b <;> simp [prismStock,layer]
    have := eq x
    omega
  have endStock : layer false Q + prismStock A R = layer false U + prismStock T R := by
    ext ⟨x,b⟩
    cases b <;> simp [prismStock,layer]
    have h : U x + T x = A x + Q x := congrFun balance x
    omega
  have join : pile (r,false) 1 + pile (r,false) 1 = pile (r,false) 2 := by
    ext z
    by_cases h : z = (r,false) <;> simp [pile,h]
  have first := send.add (Produces.of_le (le_refl (prismStock A R)))
  rw [source,endStock] at first
  have done := first.trans (route.add hit)
  rw [join] at done
  exact fail done

end Pebbling
#print axioms Pebbling.prism_residual
