module

public import Goodman.Global.ThreeSparseTail
public import Goodman.Global.ZeroPairExtended
public import Goodman.Global.SexticMediumFifthComplete

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Collect the necessary conditions from the different certified sextic
    arguments in a single counterexample localization theorem. -/
theorem bivalent_sextic_counterexample_region (P : Polynomial ℂ)
    (hd : P.natDegree = 6) (h0 : P.coeff 0 = 0) (hv : AtMostValent 2 P.eval)
    (n : ℕ) (hn : 2 < n) (hbad : bound 2 n P.coeff < ‖P.coeff n‖) :
    (n = 3 ∨ n = 4) ∧ P.coeff 1 ≠ 0 ∧ P.coeff 3 ≠ 0 ∧
    ‖P.coeff 1‖+‖P.coeff 2‖/7 < ‖P.coeff 5‖ ∧
    (n = 4 → ‖P.coeff 2‖ < ‖P.coeff 1‖) ∧
    ∃ u : ℂ, ∃ Q : Polynomial ℂ, ∃ c : ℝ,
      u ≠ 0 ∧ ‖u‖ < 1 ∧ P = X*(X-C u)*Q ∧ Q.natDegree = 4 ∧
      (∀ z ∈ Q.roots, 1 ≤ ‖z‖) ∧ Q.coeff 0 ≠ 0 ∧
      (12/5 : ℝ) < c ∧ c ≤ 4 ∧ ‖Q.coeff 1‖ = c*‖Q.coeff 0‖ ∧
      ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖) < 2*‖P.coeff 1‖ ∧
      (8-2*c)*‖P.coeff 2‖ < (c^2-6)*‖P.coeff 1‖ := by
  have hn34 : n = 3 ∨ n = 4 := by
    by_contra h
    exact (not_lt_of_ge (bivalent_sextic_goodman_from_five P hd h0 hv n (by omega))) hbad
  have h1 : P.coeff 1 ≠ 0 := by
    intro hz
    exact (not_lt_of_ge (bivalent_sextic_goodman_critical_origin P hd h0 hz hv n hn)) hbad
  have h3 : P.coeff 3 ≠ 0 := by
    intro hz
    have hh := polynomial_three_sparse_tail_goodman P 2 (by decide) h0 hv (by omega)
      (fun j hj hjd => by
        have he : j = 3 := by omega
        subst j
        exact hz) n hn
    exact (not_lt_of_ge hh) hbad
  have h5 : ‖P.coeff 1‖+‖P.coeff 2‖/7 < ‖P.coeff 5‖ := by
    by_contra h
    exact (not_lt_of_ge (bivalent_sextic_medium_fifth_goodman P hd h0 hv (le_of_not_gt h) n hn)) hbad
  have h4 : n = 4 → ‖P.coeff 2‖ < ‖P.coeff 1‖ := by
    intro he
    subst n
    by_contra h
    exact (not_lt_of_ge (bivalent_sextic_fourth_pair_region P hd h0 hv (le_of_not_gt h))) hbad
  refine ⟨hn34,h1,h3,h5,h4,?_⟩
  rcases bivalent_zero_fiber_split P h0 hv with ⟨R,hR,hE⟩ | ⟨u,Q,hu,hf,hE⟩
  · exact False.elim ((not_lt_of_ge (bivalent_sextic_simple_zero_goodman P R hd h0 hv hR hE n hn)) hbad)
  have hA := (zero_pair_coefficients P Q u hf).1
  have hu0 : u ≠ 0 := by
    intro hz
    apply h1
    rw [hA,hz,zero_mul,neg_zero]
  have hq0 : Q.coeff 0 ≠ 0 := by
    intro hz
    apply h1
    rw [hA,hz,mul_zero,neg_zero]
  have hP : P ≠ 0 := by intro hz; simp [hz] at hd
  have hdQ : Q.natDegree = 4 := by
    have hh := zero_pair_quotient_degree P Q u hf hP
    omega
  let c : ℝ := ‖Q.coeff 1‖/‖Q.coeff 0‖
  have hU : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hq0
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcEq : ‖Q.coeff 1‖ = c*‖Q.coeff 0‖ := by
    dsimp only [c]
    rw [div_mul_cancel₀ _ hU.ne']
  have hc4 : c ≤ 4 := by
    have hh := exterior_polynomial_coeff Q hE 1
    rw [hdQ] at hh
    norm_num [Nat.choose] at hh
    exact (div_le_iff₀ hU).2 hh
  have hclow : (12/5 : ℝ) < c := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) hU.le
    rw [← hcEq] at hh
    exact (not_lt_of_ge (bivalent_sextic_small_quotient_first_goodman P Q u hd hf hv hE hh n hn)) hbad
  have hrel : ‖u‖*(3*‖P.coeff 1‖+2*‖P.coeff 2‖) < 2*‖P.coeff 1‖ := by
    by_contra h
    rcases hn34 with he | he
    · subst n
      have hh := sextic_zero_pair_relative_third P Q u hd hf hE hu0 (le_of_not_gt h)
      have hr : bound 2 3 P.coeff = 5*‖P.coeff 1‖+4*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [hr] at hbad
      exact (not_lt_of_ge hh) hbad
    · subst n
      have hh := sextic_zero_pair_relative_fourth P Q u hd hf hE hu0 (le_of_not_gt h)
      have hr : bound 2 4 P.coeff = 16*‖P.coeff 1‖+10*‖P.coeff 2‖ := by
        norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
      rw [hr] at hbad
      exact (not_lt_of_ge hh) hbad
  have hadapt : (8-2*c)*‖P.coeff 2‖ < (c^2-6)*‖P.coeff 1‖ := by
    by_contra h
    exact (not_lt_of_ge (bivalent_sextic_adaptive_quotient_goodman P Q u c hd hf hv hE hc hcEq.le (le_of_not_gt h) n hn)) hbad
  exact ⟨u,Q,c,hu0,hu,hf,hdQ,hE,hq0,hclow,hc4,hcEq,hrel,hadapt⟩

end Goodman
end
end
