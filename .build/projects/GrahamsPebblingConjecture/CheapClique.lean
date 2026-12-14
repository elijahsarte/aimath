import CodegreeClique
import Lifting

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

theorem cheap_dense_double {G : SimpleGraph V} {r : V} {k p : ℕ}
    (order : Fintype.card V ≤ p)
    (cheap : ∀ C : Config V, p ≤ ∑ x, C x →
      ∃ D : Config V, D ≤ C ∧ (∑ x, D x) ≤ k + 2 ∧ Solvable G D r)
    (dense : DenseDouble G r k) (C : Config V)
    (heavy : p < ∑ x, (C x + 1) / 2) : Produces G C (pile r 2) := by
  by_cases h : p + (k + 2) ≤ ∑ x, C x
  · obtain ⟨D,le,cost,first⟩ := cheap C (by omega)
    have eq : D + (C - D) = C := by
      ext x
      have bound : D x ≤ C x := le x
      simp only [Pi.add_apply,Pi.sub_apply]
      omega
    have sum := congrArg (fun A : Config V => ∑ x, A x) eq
    simp only [Pi.add_apply,sum_add_distrib] at sum
    obtain ⟨E,le',_,second⟩ := cheap (C - D) (by omega)
    have route := first.add ((Produces.of_le le').trans second)
    have join : pile r 1 + pile r 1 = pile r 2 := by
      ext z
      by_cases hz : z = r <;> simp [pile,hz]
    rwa [eq,join] at route
  · have bound : 2 * (∑ x, (C x + 1) / 2) ≤ (∑ x, C x) +
        (univ.filter (fun x => 0 < C x)).card := by
      rw [mul_sum,card_eq_sum_ones,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      split <;> omega
    have cap := card_le_univ (univ.filter (fun x => 0 < C x))
    exact dense C (by omega) (by omega)

theorem cheap_dense_clique {G : SimpleGraph V} {k p : ℕ}
    (order : Fintype.card V ≤ p)
    (cheap : ∀ r, ∀ C : Config V, p ≤ ∑ x, C x →
      ∃ D : Config V, D ≤ C ∧ (∑ x, D x) ≤ k + 2 ∧ Solvable G D r)
    (dense : ∀ r, DenseDouble G r k) :
    Sufficient (withClique G I) (p * Fintype.card I) := by
  intro C size ⟨r,t⟩
  by_contra bad
  have cap (i : I) (hi : i ∈ univ.erase t) : layerCost C i ≤ p := by
    by_contra! h
    exact bad (donor_two C r (mem_erase.mp hi).1
      (cheap_dense_double order (cheap r) (dense r) _ h))
  have upper := sum_le_sum cap
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ t),card_univ] at upper
  have id : p * Fintype.card I = (Fintype.card I - 1) * p + p := by
    have : Nonempty I := ⟨t⟩
    rw [Nat.mul_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Fintype.card_pos (α := I))]
  have accounting : (∑ x, compressed C t x) + ∑ i ∈ univ.erase t, layerCost C i =
      ∑ z, C z := by
    classical
    have pay (i : I) : (∑ v, sent C t (v, i)) +
        (if i ≠ t then layerCost C i else 0) = ∑ v, C (v, i) := by
      by_cases hi : i = t
      · subst i
        simp [sent]
      · simp only [sent, hi, ite_false, ne_eq, not_false_eq_true, ite_true, layerCost,
          ← sum_add_distrib]
        exact sum_congr rfl (fun v _ => by omega)
    have total := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => pay i)
    rw [sum_add_distrib, ← sum_filter] at total
    have layers : univ.filter (fun i : I => i ≠ t) = univ.erase t := by ext i; simp
    rw [layers] at total
    simpa only [compressed, Fintype.sum_prod_type, sum_comm (f := fun v i => sent C t (v, i)),
      sum_comm (f := fun v i => C (v, i))] using total
  obtain ⟨D,le,_,route⟩ := cheap r (compressed C t) (by omega)
  have finish := ((Produces.of_le le).trans route).layer (⊤ : SimpleGraph I) t
  rw [layer_pile] at finish
  exact bad ((compress_legal G C t).trans finish)

theorem common_two_all_cliques [Nonempty V] [Nonempty I] {G : SimpleGraph V}
    (deg : ∀ r, RootCodegree G r 2) :
    HasPebblingNumber (withClique G I) (Fintype.card V * Fintype.card I) := by
  refine ⟨cheap_dense_clique (k := 2) le_rfl (fun r => (deg r).cheap le_rfl)
    (fun r => (deg r).fan.double), ?_⟩
  intro p hp
  simpa only [Fintype.card_prod] using order_le_sufficient hp

end Pebbling

#print axioms Pebbling.common_two_all_cliques
