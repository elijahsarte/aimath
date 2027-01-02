import CrossMoves
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem cross_local {G : SimpleGraph V} {H : SimpleGraph I} {n p : ℕ}
    (route : ∀ r (D : Config V), ∃ k, Produces G D (pile r k) ∧
      (∑ x,D x) ≤ max (n-1+4*k) (7+8*k))
    (base : Sufficient H p)
    (L : I → I → ℕ)
    (localPay : ∀ t i, Solvable H (pile i (L t i + 1)) t)
    (budget : ∀ t, (n-1)*Fintype.card I + 4*(p-1) +
      (∑ i, (4*L t i+8-n)) + 1 ≤ n*p) :
    Sufficient (G □ H) (n*p) := by
  intro C mass ⟨r,t⟩
  choose c deliver bound using fun i => route r (fun x => C (x,i))
  apply independent_fiber_delivery C c deliver
  by_contra fail
  have cap (i : I) : c i ≤ L t i := by
    by_contra! big
    apply fail
    apply Produces.trans _ (localPay t i)
    apply Produces.of_le
    intro x
    by_cases eq : x = i
    · subst x
      simpa [pile] using big
    · simp [pile,eq]
  have short : (∑ i, c i) < p :=
    lt_of_not_ge fun h => fail (base c h t)
  have total := sum_le_sum (s := univ)
    (f := fun i => ∑ x,C (x,i))
    (g := fun i => n-1+4*c i+(4*L t i+8-n))
    (fun i _ => by have := bound i; have := cap i; omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    Nat.mul_comm _ (n-1),← mul_sum] at total
  rw [Fintype.sum_prod_type,sum_comm] at mass
  have := budget t
  omega

theorem cross_extract {G : SimpleGraph V} {r : V} {n : ℕ}
    (residual : ∀ D : Config V, n ≤ ∑ x, D x →
      (¬∃ A : Config V, A ≤ D ∧ 0 < (∑ x,A x) ∧ (∑ x,A x) ≤ 4 ∧ Solvable G A r) →
      ∃ k, Produces G D (pile r k) ∧ (∑ x,D x) ≤ max (n-1+4*k) (7+8*k))
    (D : Config V) :
    ∃ k, Produces G D (pile r k) ∧ (∑ x,D x) ≤ max (n-1+4*k) (7+8*k) := by
  by_cases small : (∑ x,D x) < n
  · exact ⟨0,.of_le (by intro x; simp [pile]),by omega⟩
  by_cases cheap : ∃ A : Config V, A ≤ D ∧ 0 < (∑ x,A x) ∧
      (∑ x,A x) ≤ 4 ∧ Solvable G A r
  · obtain ⟨A,le,pos,cost,hit⟩ := cheap
    have eq : A+(D-A) = D := by
      funext x
      exact Nat.add_sub_of_le (le x)
    have mass := congrArg (fun C : Config V => ∑ x, C x) eq
    simp only [Pi.add_apply,sum_add_distrib] at mass
    obtain ⟨k,h,b⟩ := cross_extract residual (D-A)
    have combine := hit.add h
    rw [eq,fuel_join] at combine
    exact ⟨1+k,combine,by omega⟩
  · exact residual D (by omega) cheap
termination_by ∑ x,D x
decreasing_by simp only [Pi.add_apply,sum_add_distrib] at *; omega

end Pebbling
#print axioms Pebbling.cross_local
#print axioms Pebbling.cross_extract
