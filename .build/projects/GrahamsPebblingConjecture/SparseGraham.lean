import SparseCover

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {H : SimpleGraph I} {G : SimpleGraph V} [DecidableRel H.Adj] {t : I} {r : V} {p : ℕ}

theorem sparse_graham (f : Row.Frame G r)
    (base : ∀ D : Config I, p ≤ ∑ i,D i → Solvable H D t)
    (S : Finset I)
    (cover : ∀ i, i ≠ t → ¬ H.Adj i t → (univ.filter (H.Adj i)).card+p+5 < 4*Fintype.card I →
      ∃ w ∈ S, H.Adj i w ∧ H.Adj w t)
    (ratio : 8*Fintype.card I+4*S.card ≤ 5*p+3)
    (C : Config (V × I)) (size : 5*p ≤ ∑ z,C z) : Solvable (G □ H) C (r,t) := by
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  have bound : SparseBound H t (4*Fintype.card I-(p+5)) (Fintype.card I+S.card-1) :=
    sparse_cover S (fun i ne far low => cover i ne far (by omega))
  exact sparse_degree f bound base C (by omega) (by omega)

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.sparse_graham
