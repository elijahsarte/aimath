import LinearDemands
import CodegreeClique

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

theorem cheap_extract {G : SimpleGraph V} {p c : ℕ} {r : V}
    (cheap : ∀ C : Config V, p ≤ ∑ x, C x →
      ∃ D : Config V, D ≤ C ∧ (∑ x, D x) ≤ c ∧ Solvable G D r)
    (C : Config V) : ∃ q, Produces G C (pile r q) ∧ (∑ x, C x) < p + c * q := by
  by_cases small : (∑ x, C x) < p
  · exact ⟨0, Produces.of_le (fun x => by simp [pile]),by simpa⟩
  obtain ⟨D,le,cost,first⟩ := cheap C (by omega)
  have eq : D + (C - D) = C := by
    ext x
    have bound : D x ≤ C x := le x
    simp only [Pi.add_apply,Pi.sub_apply]
    omega
  have total := congrArg (fun A : Config V => ∑ x, A x) eq
  simp only [Pi.add_apply,sum_add_distrib] at total
  have positive : 0 < ∑ x, D x := by
    by_contra! h
    have empty : D = 0 := by
      ext x
      have bound : D x ≤ ∑ z, D z := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ x)
      exact Nat.eq_zero_of_le_zero (bound.trans h)
    rw [empty] at first
    obtain ⟨R,walk⟩ := first
    rcases walk.cases_head with e|⟨_,step,_⟩
    · have := congrFun e r
      simp [pile] at this
      omega
    · generalize e : (0 : Config V) = A at step
      cases step with
      | @move B x y adj =>
        have := congrFun e x
        simp [pile] at this
  obtain ⟨q,route,bound⟩ := cheap_extract cheap (C - D)
  refine ⟨1 + q,?_,?_⟩
  · have combine := first.add route
    have join : pile r 1 + pile r q = pile r (1 + q) := by
      ext x
      by_cases h : x = r <;> simp [pile,h]
    rwa [eq,join] at combine
  · rw [Nat.mul_add,Nat.mul_one]
    omega
termination_by ∑ x, C x
decreasing_by simp only [Pi.add_apply,sum_add_distrib] at *; omega

theorem cheap_partner {G : SimpleGraph V} {H : SimpleGraph I} {p c q : ℕ}
    (cheap : ∀ r, ∀ C : Config V, p ≤ ∑ x, C x →
      ∃ D : Config V, D ≤ C ∧ (∑ x, D x) ≤ c ∧ Solvable G D r)
    (partner : Sufficient H q) :
    Sufficient (G □ H) ((p - 1) * Fintype.card I + c * (q - 1) + 1) := by
  intro C size ⟨r,t⟩
  choose credit route cap using fun i => cheap_extract (cheap r) (fun x => C (x,i))
  apply independent_fiber_delivery C credit route
  apply partner
  by_contra! fail
  have upper := sum_le_sum (s := univ) (f := fun i => ∑ x, C (x,i))
    (g := fun i => p - 1 + c * credit i) (fun i _ => by have := cap i; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Nat.mul_comm _ (p - 1),← mul_sum] at upper
  rw [Fintype.sum_prod_type,sum_comm] at size
  have := Nat.mul_le_mul_left c (show (∑ i, credit i) ≤ q - 1 by omega)
  omega

theorem codegree_partner {G : SimpleGraph V} {H : SimpleGraph I} {q : ℕ}
    (deg : ∀ r, RootCodegree G r 2) (partner : Sufficient H q)
    (threshold : (Fintype.card V - 1) * Fintype.card I + 4 * (q - 1) + 1 ≤
      Fintype.card V * q) :
    Sufficient (G □ H) (Fintype.card V * q) := by
  intro C h
  exact cheap_partner (fun r => (deg r).cheap le_rfl) partner C (threshold.trans h)

end Pebbling
#print axioms Pebbling.codegree_partner
