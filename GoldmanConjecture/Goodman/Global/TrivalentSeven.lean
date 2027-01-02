module

public import Goodman.Global.FourNearDegree

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Explicit four-factor bounds for a trivalent polynomial of degree seven. -/
theorem trivalent_seven_pair_block (P : Polynomial ℂ) (hd : P.natDegree = 7)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval) :
    ‖P.coeff 4‖ ≤ 24*‖P.coeff 1‖+12*‖P.coeff 2‖+4*‖P.coeff 3‖ ∧
    ‖P.coeff 5‖ ≤ 45*‖P.coeff 1‖+20*‖P.coeff 2‖+6*‖P.coeff 3‖ ∧
    ‖P.coeff 6‖ ≤ 36*‖P.coeff 1‖+15*‖P.coeff 2‖+4*‖P.coeff 3‖ ∧
    ‖P.coeff 7‖ ≤ 10*‖P.coeff 1‖+4*‖P.coeff 2‖+‖P.coeff 3‖ := by
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have h4 := polynomial_pair_block_envelope P 3 2 (by omega) hder hv 4 (by decide)
  have h5 := polynomial_pair_block_envelope P 3 2 (by omega) hder hv 5 (by decide)
  have h6 := polynomial_pair_block_envelope P 3 2 (by omega) hder hv 6 (by decide)
  have h7 := polynomial_pair_block_envelope P 3 2 (by omega) hder hv 7 (by decide)
  norm_num [pairBlockEnvelope,pairBlockBase,jetRestore,jetPrefix,hornerMoment,hornerMass,h0] at h4 h5 h6 h7
  exact ⟨by linarith only [h4],by linarith only [h5],by linarith only [h6],by linarith only [h7]⟩

/-- All the tail rows of a trivalent degree-seven polynomial, without a
    coefficient balance condition. The first unproved row is index four. -/
theorem trivalent_seven_goodman_from_five (P : Polynomial ℂ) (hd : P.natDegree = 7)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval) (n : ℕ) (hn : 5 ≤ n) :
    ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  have h := trivalent_seven_pair_block P hd h0 hv
  have hrow : bound 3 n P.coeff = D 3 1 n*‖P.coeff 1‖+D 3 2 n*‖P.coeff 2‖+D 3 3 n*‖P.coeff 3‖ := by
    norm_num [bound,Finset.sum_range_succ]
  have hA := norm_nonneg (P.coeff 1)
  have hB := norm_nonneg (P.coeff 2)
  have hC := norm_nonneg (P.coeff 3)
  by_cases h5 : n = 5
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    linarith only [h.2.1,hA,hB,hC]
  by_cases h6 : n = 6
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    linarith only [h.2.2.1,hA,hB,hC]
  by_cases h7 : n = 7
  · subst n
    rw [hrow]
    norm_num [D,Nat.factorial]
    linarith only [h.2.2.2,hA,hB,hC]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n),norm_zero]
  unfold bound
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (d_nonneg 3 (j+1) n
    (by have hh := Finset.mem_range.mp hj; omega) (by omega)) (norm_nonneg _))

/-- The remaining trivalent row is also covered when the second and third
    initial coefficients together dominate five times the first. -/
theorem trivalent_seven_balanced_goodman (P : Polynomial ℂ) (hd : P.natDegree = 7)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval)
    (hb : 5*‖P.coeff 1‖ ≤ ‖P.coeff 2‖+‖P.coeff 3‖)
    (n : ℕ) (hn : 3 < n) : ‖P.coeff n‖ ≤ bound 3 n P.coeff := by
  by_cases h4 : n = 4
  · subst n
    have h := (trivalent_seven_pair_block P hd h0 hv).1
    have he : bound 3 4 P.coeff = 14*‖P.coeff 1‖+14*‖P.coeff 2‖+6*‖P.coeff 3‖ := by
      norm_num [bound,D,Finset.sum_range_succ,Nat.factorial]
    rw [he]
    linarith only [h,hb]
  exact trivalent_seven_goodman_from_five P hd h0 hv n (by omega)

/-- The first open row is the only possible violation in degree at most p+4,
    p>=3. For p>=4 even that row follows from the four-factor theorem. -/
theorem polynomial_degree_le_p_add_four_goodman_tail (P : Polynomial ℂ) (p : ℕ)
    (hp : 3 ≤ p) (hd : P.natDegree ≤ p+4) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p+2 ≤ n) :
    ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hsmall : P.natDegree ≤ p+3
  · exact polynomial_degree_le_p_add_three_goodman P p (by omega) hsmall h0 hv n (by omega)
  by_cases hp3 : p = 3
  · subst p
    exact trivalent_seven_goodman_from_five P (by omega) h0 hv n (by omega)
  exact polynomial_degree_le_p_add_four_goodman P p (by omega) hd h0 hv n (by omega)

/-- A degree-seven trivalent counterexample must be a fourth-row violation
    with a dominant linear coefficient. -/
theorem trivalent_seven_counterexample_region (P : Polynomial ℂ) (hd : P.natDegree ≤ 7)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 3 P.eval) (n : ℕ) (hn : 3 < n)
    (hbad : bound 3 n P.coeff < ‖P.coeff n‖) :
    P.natDegree = 7 ∧ n = 4 ∧ ‖P.coeff 2‖+‖P.coeff 3‖ < 5*‖P.coeff 1‖ := by
  have hd7 : P.natDegree = 7 := by
    have h := polynomial_counterexample_degree_lower P 3 n (by decide) h0 hv hn hbad
    omega
  have hn4 : n = 4 := by
    by_contra h
    exact (not_lt_of_ge (trivalent_seven_goodman_from_five P hd7 h0 hv n (by omega))) hbad
  refine ⟨hd7,hn4,?_⟩
  by_contra h
  exact (not_lt_of_ge (trivalent_seven_balanced_goodman P hd7 h0 hv (le_of_not_gt h) n hn)) hbad

end Goodman
end
end
