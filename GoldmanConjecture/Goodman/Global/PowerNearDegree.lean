module

public import Goodman.Global.NearDegreeComplete
public import Goodman.Global.PowerSparseLift
public import Mathlib.Algebra.Polynomial.Expand

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Sparsity itself supplies the expansion identity. -/
theorem sparse_polynomial_expand_contract (P : Polynomial ℂ) (m : ℕ)
    (hm : 0 < m) (hs : ∀ j, ¬ m ∣ j → P.coeff j = 0) :
    expand ℂ m (contract m P) = P := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  change (expand ℂ m (contract m P)).coeff j = P.coeff j
  rw [coeff_expand hm]
  by_cases hj : m ∣ j
  · rw [ite_eq_left hj,coeff_contract hm.ne',Nat.div_mul_cancel hj]
  · rw [ite_eq_right hj,hs j hj]

/-- Lift the near-degree result to actual power compositions. -/
theorem expanded_near_degree_goodman (P : Polynomial ℂ) (m p : ℕ)
    (hm : 0 < m) (hp : 2 ≤ p) (hd : P.natDegree ≤ p+3)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent (m*p) (expand ℂ m P).eval)
    (n : ℕ) (hn : m*p < n) :
    ‖(expand ℂ m P).coeff n‖ ≤ bound (m*p) n (expand ℂ m P).coeff := by
  have he : (expand ℂ m P).eval = fun z => P.eval (z^m) := by
    funext z
    exact expand_eval m P z
  rw [he] at hv
  apply analytic_power_sparse_goodman m p hm P.eval (polynomial_eval_analytic_on P disk) hv
    P.coeff (expand ℂ m P).coeff _ _ _ n hn
  · intro j
    exact coeff_expand_mul' hm P j
  · intro j hj
    rw [coeff_expand hm,ite_eq_right hj]
  · intro hval k hk
    exact polynomial_degree_le_p_add_three_goodman P p hp hd h0 hval k hk

/-- Arbitrary power-sparse polynomials at the scaled near-degree threshold. -/
theorem sparse_power_near_degree_goodman (P : Polynomial ℂ) (m p : ℕ)
    (hm : 0 < m) (hp : 2 ≤ p) (hd : P.natDegree ≤ m*(p+3))
    (h0 : P.coeff 0 = 0) (hs : ∀ j, ¬ m ∣ j → P.coeff j = 0)
    (hv : AtMostValent (m*p) P.eval) (n : ℕ) (hn : m*p < n) :
    ‖P.coeff n‖ ≤ bound (m*p) n P.coeff := by
  let Q := contract m P
  have he : expand ℂ m Q = P := sparse_polynomial_expand_contract P m hm hs
  have hdeg := congrArg Polynomial.natDegree he
  rw [natDegree_expand] at hdeg
  have hdQ : Q.natDegree ≤ p+3 := by
    by_contra h
    have ht := mul_lt_mul_of_pos_right (lt_of_not_ge h) hm
    rw [hdeg, Nat.mul_comm (p+3) m] at ht
    exact (not_lt_of_ge hd) ht
  have hQ0 : Q.coeff 0 = 0 := by
    rw [← coeff_expand_mul' hm Q 0,mul_zero,he,h0]
  rw [← he] at hv ⊢
  exact expanded_near_degree_goodman Q m p hm hp hdQ hQ0 hv n hn

end Goodman
end
end
