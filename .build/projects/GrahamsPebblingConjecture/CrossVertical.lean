import CrossFractional
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {t : I} {r : V}

theorem vertical_pool (C : Config (V × I)) (S : Finset I)
    (adj : ∀ i ∈ S, H.Adj i t)
    (base : ∀ A : Config V, Fintype.card V ≤ ∑ x,A x → Solvable G A r)
    (fail : ¬Solvable (G □ H) C (r,t)) :
    (∑ x,C (x,t)) + (∑ i ∈ S,∑ x,C (x,i)/2) < Fintype.card V := by
  let D := fun x => C (x,t) + ∑ i ∈ S,C (x,i)/2
  have step (x : V) : Produces (G □ H)
      (∑ i,pile (x,i) (C (x,i))) (pile (x,t) (D x)) := by
    let col : H →g (G □ H) := (SimpleGraph.boxProdRight G H x).toHom
    have move := (cross_pool (c := fun i => C (x,i)) S adj).map col
    have eq : pushConfig col (pile t (D x)) = pile (x,t) (D x) := by
      ext ⟨y,i⟩
      by_cases e : y = x
      · subst y; simp [pushConfig,col,pile,eq_comm]
      simp [pushConfig,col,pile,e]
    rw [← eq]
    exact move
  have all := Produces.sum univ _ _ (fun x _ => step x)
  have start : (∑ x, ∑ i,pile (x,i) (C (x,i))) = C := by
    ext ⟨y,j⟩
    simp [pile,ite_and]
  have endgame : (∑ x,pile (x,t) (D x)) = layer t D := by
    ext ⟨y,j⟩
    by_cases e : j = t <;> simp [pile,layer,e]
  rw [start,endgame] at all
  by_contra! big
  apply fail
  have done := (base D (by unfold D; rw [sum_add_distrib,sum_comm (s := univ) (t := S)]; exact big)).layer H t
  rw [layer_pile] at done
  exact all.trans done

end Pebbling
#print axioms Pebbling.vertical_pool
