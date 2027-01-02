module

public import Goodman.Global.PowerNearDegree
public import Goodman.Global.SexticMediumFifthComplete
public import Goodman.Global.ZeroPairFourthNewton
public import Goodman.Global.SimpleZeroSevenPolar

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Transfer any verified complete lower-valence polynomial row theorem
    to an actual polynomial expansion, with no degree restriction. -/
theorem expanded_goodman_of_rows (Q : Polynomial ℂ) (m p : ℕ)
    (hm : 0 < m) (hv : AtMostValent (m*p) (expand ℂ m Q).eval)
    (hrow : AtMostValent p Q.eval → ∀ n, p < n → ‖Q.coeff n‖ ≤ bound p n Q.coeff)
    (n : ℕ) (hn : m*p < n) :
    ‖(expand ℂ m Q).coeff n‖ ≤ bound (m*p) n (expand ℂ m Q).coeff := by
  have he : (expand ℂ m Q).eval = fun z => Q.eval (z^m) := by
    funext z
    exact expand_eval m Q z
  rw [he] at hv
  apply analytic_power_sparse_goodman m p hm Q.eval (polynomial_eval_analytic_on Q disk) hv
    Q.coeff (expand ℂ m Q).coeff _ _ hrow n hn
  · intro j
    exact coeff_expand_mul' hm Q j
  · intro j hj
    rw [coeff_expand hm,ite_eq_right hj]

/-- Actual sparse polynomials of degree six times the expansion factor,
    with valence at most twice that factor, in the medium-fifth region. -/
theorem sparse_power_medium_fifth_goodman (P : Polynomial ℂ) (m : ℕ)
    (hm : 0 < m) (hd : P.natDegree = m*6) (h0 : P.coeff 0 = 0)
    (hs : ∀ j, ¬ m ∣ j → P.coeff j = 0)
    (hv : AtMostValent (m*2) P.eval)
    (hsmall : ‖P.coeff (m*5)‖ ≤ ‖P.coeff m‖+‖P.coeff (m*2)‖/7)
    (n : ℕ) (hn : m*2 < n) : ‖P.coeff n‖ ≤ bound (m*2) n P.coeff := by
  let Q := contract m P
  have he : expand ℂ m Q = P := sparse_polynomial_expand_contract P m hm hs
  have hd' := congrArg Polynomial.natDegree he
  rw [natDegree_expand,hd] at hd'
  have hdQ : Q.natDegree = 6 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · have ht := mul_lt_mul_of_pos_right hh hm
      rw [hd', Nat.mul_comm 6 m] at ht
      exact (lt_irrefl _) ht
    · have ht := mul_lt_mul_of_pos_right hh hm
      rw [hd', Nat.mul_comm 6 m] at ht
      exact (lt_irrefl _) ht
  have hc (j : ℕ) : P.coeff (m*j) = Q.coeff j := by
    rw [← he,coeff_expand_mul' hm Q j]
  have hQ0 : Q.coeff 0 = 0 := by rw [← hc 0,mul_zero,h0]
  have hQsmall : ‖Q.coeff 5‖ ≤ ‖Q.coeff 1‖+‖Q.coeff 2‖/7 := by
    rw [← hc 5,← hc 1,← hc 2,mul_one]
    exact hsmall
  rw [← he] at hv ⊢
  apply expanded_goodman_of_rows Q m 2 hm hv _ n hn
  intro hval k hk
  exact bivalent_sextic_medium_fifth_goodman Q hdQ hQ0 hval hQsmall k hk

/-- A degree-unrestricted lift of the seven-polar simple-zero class.
    The exterior condition is on the reduced quotient, not on P itself. -/
theorem expanded_simple_zero_seven_polar_goodman (Q R : Polynomial ℂ) (m : ℕ)
    (hm : 0 < m) (hf : Q = X*R) (hE : ∀ z ∈ R.roots, 1 ≤ ‖z‖)
    (hpolar : (exteriorPolar R).natDegree ≤ 7)
    (hv : AtMostValent (m*2) (expand ℂ m Q).eval)
    (n : ℕ) (hn : m*2 < n) :
    ‖(expand ℂ m Q).coeff n‖ ≤ bound (m*2) n (expand ℂ m Q).coeff := by
  apply expanded_goodman_of_rows Q m 2 hm hv _ n hn
  intro _ k hk
  exact simple_zero_seven_polar_goodman Q R hf hE hpolar k hk

end Goodman
end
end
