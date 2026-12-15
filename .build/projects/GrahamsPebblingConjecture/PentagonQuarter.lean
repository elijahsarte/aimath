import PentagonQuarterBound
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


theorem pentagon_quarter_order {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) (size : 5*p+max (p/2) ((6*p+12*Fintype.card V)/35) ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  have n := order_le_rooted_sufficient r base
  exact pentagon_quarter_bound base two ia atgt ij jb bt it ib aj ab jt cover C size
    (by omega) (by omega)

theorem pentagon_eighteen_thirty_fifths {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) (size : 5*p+18*p/35 ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  have n := order_le_rooted_sufficient r base
  exact pentagon_quarter_bound base two ia atgt ij jb bt it ib aj ab jt cover C size
    (by omega) (by omega)

end Pebbling
#print axioms Pebbling.pentagon_quarter_order
#print axioms Pebbling.pentagon_eighteen_thirty_fifths
