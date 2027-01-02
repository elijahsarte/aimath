import RowOptimum

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem count_moves {G : SimpleGraph V} {C D : Config V} (m : Moves G C D) :
    ∃ f : V → V → ℕ, (∀ v w, ¬ G.Adj v w → f v w = 0) ∧
      ∀ v, D v + 2 * (∑ w, f v w) = C v + ∑ w, f w v := by
  induction m with
  | refl => exact ⟨fun _ _ => 0,by simp,by simp⟩
  | tail _ step ih =>
    obtain ⟨f,edge,bal⟩ := ih
    cases step with
    | @move R x y e =>
      refine ⟨fun v w => f v w + if v = x ∧ w = y then 1 else 0,?_,?_⟩
      · intro v w no
        dsimp only
        rw [edge v w no]
        split
        · rename_i h
          obtain ⟨rfl,rfl⟩ := h
          exact (no e).elim
        simp
      intro v
      specialize bal v
      simp only [Pi.add_apply,pile] at bal ⊢
      by_cases vx : v = x <;> by_cases vy : v = y <;>
        simp [sum_add_distrib,vx,vy,e.ne,e.ne.symm] at bal ⊢ <;> omega

theorem flow_bound (T A X Y B F m n k l r s u v w z : ℕ)
    (ht : F+2*(u+v) ≤ T+m+n)
    (ha : 2*(m+r) ≤ A+u+w)
    (hi : 2*(w+k) ≤ X+r+l)
    (hj : 2*(z+l) ≤ Y+s+k)
    (hb : 2*(n+s) ≤ B+v+z) :
    F ≤ T + optimum A X Y B := by
  have both : m+n ≤ optimum A X Y B + (u+v) := by
    by_cases mu : m < u
    · by_cases nv : n ≤ v
      · omega
      have alone : n-v ≤ optimum A X Y B + (u-m) := by
        apply le_trans _ (Nat.add_le_add_right (le_max_left _ _) _)
        unfold straight arm
        omega
      omega
    by_cases nv : n < v
    · have alone : m-u ≤ optimum A X Y B + (v-n) := by
        apply le_trans _ (Nat.add_le_add_right (le_max_left _ _) _)
        unfold straight arm
        omega
      omega
    by_cases dir : l ≤ k
    · have h := one_way A X Y B (m-u) (n-v) (k-l) r (by omega) (by omega) (by omega)
      omega
    have h := one_way B Y X A (n-v) (m-u) (l-k) s (by omega) (by omega) (by omega)
    rw [optimum_symm] at h
    omega
  omega

end Pebbling.Row
#print axioms Pebbling.Row.count_moves
#print axioms Pebbling.Row.flow_bound
