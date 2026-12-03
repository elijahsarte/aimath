module

public import Goodman.Global.ThreeNearDegree
public import Goodman.Global.QuinticPairs
public import Goodman.Global.SparseLeading

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Arbitrary-degree sparse tails satisfy the sharp Goodman leading row.
    The actual polynomial, not an independent array, supplies the valence. -/
theorem polynomial_sparse_leading_goodman (P : Polynomial ℂ) (p : ℕ)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval) (hd : p < P.natDegree)
    (hs : ∀ j, p < j → j < P.natDegree → P.coeff j = 0) :
    ‖P.coeff P.natDegree‖ ≤ bound p P.natDegree P.coeff := by
  let N := P.natDegree-1
  have hN : N+1 = P.natDegree := by dsimp [N]; omega
  have hpN : p ≤ N := by omega
  have he : P.eval = fun z => (∑ j ∈ Finset.range (N+1), P.coeff j*z^j) + P.coeff (N+1)*z^(N+1) := by
    funext z
    rw [Polynomial.eval_eq_sum_range,← hN,Finset.sum_range_succ]
  have hh := sparse_tail_leading_bound p N P.coeff hpN h0
    (fun j hj hjN => hs j hj (by omega)) (by rw [← he]; exact hv)
  rw [hN] at hh
  apply hh.trans
  unfold bound
  apply Finset.sum_le_sum
  intro j hj
  have hjp : j+1 ≤ p := by have h := Finset.mem_range.mp hj; omega
  have hjr : ((j+1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hjp
  have hw := (d_first_ge_linear p (j+1) (by omega) hjp).trans
    (d_target_mono p (j+1) (p+1) P.natDegree (by omega) hjp (by omega) (by omega))
  have hone : (1 : ℝ) ≤ D p (j+1) P.natDegree := by linarith only [hw,hjr]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (norm_nonneg (P.coeff (j+1)))

/-- A single result covers degree at most p+3 for every p≥2. -/
theorem polynomial_degree_le_p_add_three_goodman (P : Polynomial ℂ) (p : ℕ)
    (hp : 2 ≤ p) (hd : P.natDegree ≤ p+3) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n) :
    ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases htail : P.natDegree < n
  · rw [coeff_eq_zero_of_natDegree_lt htail,norm_zero]
    unfold bound
    exact Finset.sum_nonneg (fun j hj => mul_nonneg
      (d_nonneg p (j+1) n (by have hh := Finset.mem_range.mp hj; omega) hn) (norm_nonneg _))
  by_cases h1 : P.natDegree = p+1
  · have he : n = P.natDegree := by omega
    rw [he]
    exact polynomial_sparse_leading_goodman P p h0 hv (by omega) (by intro j hj hj'; omega)
  by_cases h2 : P.natDegree = p+2
  · exact polynomial_degree_p_add_two_goodman P p h2 h0 hv n hn
  have h3 : P.natDegree = p+3 := by omega
  by_cases hp2 : p = 2
  · subst p
    exact bivalent_quintic_goodman P (by omega) h0 hv n hn
  · exact polynomial_degree_p_add_three_goodman P p (by omega) h3 h0 hv n hn

/-- Any counterexample with p≥2 must escape the certified near-degree range. -/
theorem polynomial_counterexample_degree_lower (P : Polynomial ℂ) (p n : ℕ)
    (hp : 2 ≤ p) (h0 : P.coeff 0 = 0) (hv : AtMostValent p P.eval)
    (hn : p < n) (hbad : bound p n P.coeff < ‖P.coeff n‖) :
    p+4 ≤ P.natDegree := by
  by_contra hh
  exact (not_lt_of_ge (polynomial_degree_le_p_add_three_goodman P p hp (by omega) h0 hv n hn)) hbad

end Goodman
end
end
