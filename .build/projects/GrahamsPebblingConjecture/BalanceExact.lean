import RowBalance
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C D : Config V}

theorem balance_realize (f : V → V → ℕ)
    (edge : ∀ v w, ¬ G.Adj v w → f v w = 0)
    (bal : ∀ v, D v + 2*(∑ w,f v w) ≤ C v + ∑ w,f w v) :
    Produces G C D := by
  classical
  generalize size : (∑ v, ∑ w,f v w) = n
  induction n using Nat.strong_induction_on generalizing f C with
  | ind n ih =>
    by_cases active : ∃ x y, 2 ≤ C x ∧ 0 < f x y
    · obtain ⟨x,y,hx,hy⟩ := active
      have adj : G.Adj x y := by
        by_contra no
        exact hy.ne' (edge x y no)
      let g := fun v w => f v w - if v = x ∧ w = y then 1 else 0
      have eq (v w) : f v w = g v w + (if v = x ∧ w = y then 1 else 0) := by
        unfold g
        split
        · rename_i b; rcases b with ⟨rfl,rfl⟩; omega
        simp
      have dec : (∑ v,∑ w,g v w)+1 = n := by
        rw [← size]
        conv_rhs => enter [2,v,2,w]; rw [eq v w]
        have delta (v : V) : (∑ w : V, if v = x ∧ w = y then 1 else 0 : ℕ) = pile x 1 v := by
          by_cases e : v = x <;> simp [e,pile]
        simp only [sum_add_distrib,delta]
        simp [pile]
      let R := C-pile x 2
      have split : R+pile x 2 = C := by
        ext z
        by_cases e : z = x
        · subst z; simp [R,pile]; omega
        simp [R,pile,e]
      have step := (Produces.of_le (le_refl R)).add (Produces.move adj)
      rw [split] at step
      apply step.trans
      apply ih (∑ v,∑ w,g v w) (by omega) g _ _ rfl
      · intro v w no
        simp [g,edge v w no]
      intro v
      have b := bal v
      have s := congrFun split v
      have out : (∑ w,f v w) = (∑ w,g v w) + pile x 1 v := by
        simp_rw [eq v]
        by_cases e : v = x <;> simp [sum_add_distrib,pile,e]
      have inc : (∑ w,f w v) = (∑ w,g w v) + pile y 1 v := by
        simp_rw [fun w => eq w v]
        by_cases d : v = y <;> simp [sum_add_distrib,pile,d]
      rw [out,inc] at b
      by_cases vx : v = x <;> simp [Pi.add_apply,pile,vx] at b s ⊢ <;> omega
    have le (v) (_ : v ∈ univ) : (∑ w,f v w) ≤ ∑ w,f w v := by
      by_cases small : C v < 2
      · have := bal v; omega
      have none (w) : f v w = 0 := Nat.eq_zero_of_not_pos
        (fun big => active ⟨v,w,le_of_not_gt small,big⟩)
      simp [none]
    have same : (∑ v,∑ w,f v w) = ∑ v,∑ w,f w v := sum_comm
    apply Produces.of_le
    intro v
    have := (sum_eq_sum_iff_of_le le).mp same v (mem_univ _)
    have := bal v
    change D v ≤ C v
    omega

end Pebbling
#print axioms Pebbling.balance_realize
