import CrossLocal
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem cross_subset {G : SimpleGraph V} {H : SimpleGraph I} {n p : ℕ}
    (route : ∀ r (D : Config V), ∃ k, Produces G D (pile r k) ∧
      (∑ x,D x) ≤ max (n-1+4*k) (7+8*k))
    (base : Sufficient H p)
    (L : I → I → ℕ)
    (localPay : ∀ t i, Solvable H (pile i (L t i + 1)) t)
    (budget : ∀ t (S : Finset I), (n-1)*Fintype.card I + 4*(p-1) +
      4*min (p-1) (∑ i ∈ S, L t i) + 1 ≤ n*p + (n-8)*S.card)
    (large : 8 ≤ n) :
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
  let S := univ.filter (fun i => n ≤ 4*c i+8)
  have pay (i : I) : (∑ x,C (x,i)) + (if i ∈ S then n-8 else 0) ≤
      n-1+4*c i+(if i ∈ S then 4*c i else 0) := by
    have := bound i
    simp only [S,mem_filter,mem_univ,true_and]
    split <;> omega
  have total := sum_le_sum (s := univ) fun i _ => pay i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    Nat.mul_comm _ (n-1),← mul_sum,← sum_filter,← sum_filter] at total
  have sub : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [sub,sum_const,smul_eq_mul,Nat.mul_comm _ (n-8),← mul_sum] at total
  have a := sum_le_sum_of_subset (f := c) (subset_univ S)
  have b := sum_le_sum (s := S) fun i _ => cap i
  rw [Fintype.sum_prod_type,sum_comm] at mass
  have := budget t S
  omega
end Pebbling
#print axioms Pebbling.cross_subset
