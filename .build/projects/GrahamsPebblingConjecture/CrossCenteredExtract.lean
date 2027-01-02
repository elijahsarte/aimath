import CrossMoves
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem cross_extract_centered {G : SimpleGraph V} {r z : V} {n : ℕ}
    (residual : ∀ D : Config V, n ≤ ∑ x, D x →
      (¬∃ A : Config V, A ≤ D ∧ 0 < (∑ x,A x) ∧ (∑ x,A x) ≤ 4 ∧ Solvable G A r) →
      ∃ k, Produces G D (pile r k) ∧ (∑ x,D x) ≤ max (n-1+4*k) (7+8*k) ∧
        ((∑ x,D x) ≤ n-1+4*k ∨ 2*(∑ x,D x) ≤ D z+7+8*k))
    (D : Config V) :
    ∃ k, Produces G D (pile r k) ∧ (∑ x,D x) ≤ max (n-1+4*k) (7+8*k) ∧
      ((∑ x,D x) ≤ n-1+4*k ∨ 2*(∑ x,D x) ≤ D z+7+8*k) := by
  by_cases small : (∑ x,D x) < n
  · exact ⟨0,.of_le (by intro x; simp [pile]),by omega,Or.inl (by omega)⟩
  by_cases cheap : ∃ A : Config V, A ≤ D ∧ 0 < (∑ x,A x) ∧
      (∑ x,A x) ≤ 4 ∧ Solvable G A r
  · obtain ⟨A,le,pos,cost,hit⟩ := cheap
    have eq : A+(D-A) = D := by
      funext x
      exact Nat.add_sub_of_le (le x)
    have mass := congrArg (fun C : Config V => ∑ x, C x) eq
    simp only [Pi.add_apply,sum_add_distrib] at mass
    obtain ⟨k,h,b,q⟩ := cross_extract_centered residual (D-A)
    have combine := hit.add h
    rw [eq,fuel_join] at combine
    have drop : (D-A) z ≤ D z := Nat.sub_le ..
    exact ⟨1+k,combine,by omega,by rcases q with q|q <;> omega⟩
  · exact residual D (by omega) cheap
termination_by ∑ x,D x
decreasing_by simp only [Pi.add_apply,sum_add_distrib] at *; omega

end Pebbling
#print axioms Pebbling.cross_extract_centered
