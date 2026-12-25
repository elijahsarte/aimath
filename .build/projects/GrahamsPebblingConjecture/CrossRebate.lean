import CrossVertical
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} {p : ℕ}

theorem CrossFamily.rebate (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (base : Sufficient H p) (S : I → Finset I) (L : I → I → ℕ)
    (adj : ∀ t, ∀ i ∈ S t, H.Adj i t)
    (pay : ∀ t i, i ≠ t → i ∉ S t → Solvable H (pile i (L t i+1)) t)
    (budget : ∀ t, (Fintype.card V-1)*Fintype.card I + 2*(p-1) +
      (∑ i, max (2*L t i) (6*L t i+8-Fintype.card V)) + 1 ≤ Fintype.card V*p) :
    Sufficient (G □ H) (Fintype.card V*p) := by
  intro C mass ⟨r,t⟩
  choose c deliver bound using fun i => h.route r (fun x => C (x,i))
  by_contra bad
  have fail : ¬Solvable H c t := fun go => bad (independent_fiber_delivery C c deliver go)
  have short : (∑ i,c i) < p := lt_of_not_ge fun le => fail (base c le t)
  let M := fun i => ∑ x,C (x,i)
  let P := fun i => ∑ x,C (x,i)/2
  let fee := fun i => max (2*L t i) (6*L t i+8-Fintype.card V)
  have pool : M t + (∑ i ∈ S t,P i) < Fintype.card V :=
    vertical_pool C _ (adj t) (fun A a => h.sufficient (by omega) A a r) bad
  have localBound (i : I) (_ : i ∈ univ) :
      M i + (if i=t then Fintype.card V-1 else 0) ≤
        Fintype.card V-1+2*c i+fee i+(if i=t then M t else 0)+
          (if i ∈ S t then P i else 0) := by
    by_cases e : i=t
    · subst i; simp; omega
    have b : M i ≤ max (Fintype.card V-1+4*c i) (7+8*c i) := bound i
    simp only [e,ite_false,add_zero]
    by_cases near : i ∈ S t
    · rw [ite_eq_left near]
      have cap := cross_pool_limit ∅ (by simp)
        (show Solvable H (pile i (1+1)) t from Produces.move (adj t i near)) fail
      simp at cap
      have pairs := sum_le_sum (s := univ) (fun x _ =>
        show C (x,i) ≤ 2*(C (x,i)/2)+1 by omega)
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at pairs
      change M i ≤ 2*P i+Fintype.card V at pairs
      omega
    have cap := cross_pool_limit ∅ (by simp) (pay t i e near) fail
    simp at cap
    unfold fee
    omega
  have total := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,Nat.mul_comm _ (Fintype.card V-1),← mul_sum] at total
  simp only [sum_ite_eq',mem_univ,ite_true,← sum_filter] at total
  rw [Fintype.sum_prod_type,sum_comm] at mass
  change Fintype.card V*p ≤ ∑ i,M i at mass
  have := budget t
  unfold fee at total
  simp at total
  omega
end Pebbling
#print axioms Pebbling.CrossFamily.rebate
