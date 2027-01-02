module

public import Goodman.Global.NearDegreeComplete
public import Goodman.Global.SaturatedFiber
public import Goodman.Composition.KoebeSeries

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A pointwise degree criterion for the saturated origin case. The
    ordinary exterior binomial estimate already fits the Goodman weight
    when the target index is sufficiently large relative to the degree. -/
theorem saturated_origin_goodman_row (P : Polynomial ℂ) (p n : ℕ)
    (hp : 0 < p) (hn : p < n) (hv : AtMostValent p P.eval)
    (hlow : ∀ j < p, P.coeff j = 0) (hd : P.natDegree ≤ n+2*p-1) :
    ‖P.coeff n‖ ≤ bound p n P.coeff := by
  have he : bound p n P.coeff = D p p n*‖P.coeff p‖ := by
    unfold bound
    rw [Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr (by omega))]
    · rw [show p-1+1 = p by omega]
    · intro j hj hne
      have hjp : j+1 < p := by have hh := Finset.mem_range.mp hj; omega
      rw [hlow _ hjp,norm_zero,mul_zero]
  have hbin := saturated_origin_coeff_bound P p hv hlow (n-p)
  rw [show p+(n-p) = n by omega] at hbin
  have hchoose : (P.natDegree-p).choose (n-p) ≤ (n+p-1).choose (n-p) :=
    Nat.choose_le_choose _ (by omega)
  have hsym := Nat.choose_symm (n := n+p-1) (k := 2*p-1) (by omega)
  rw [show n+p-1-(2*p-1) = n-p by omega] at hsym
  have hw : ((P.natDegree-p).choose (n-p) : ℝ) ≤ D p p n := by
    rw [d_diagonal_eq_choose hp hn,← hsym]
    exact_mod_cast hchoose
  rw [he]
  exact hbin.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

/-- The entire saturated-origin coefficient sequence satisfies the Goodman
    inequalities for any positive valence and degree at most three times
    that valence. -/
theorem saturated_origin_degree_three_p_goodman (P : Polynomial ℂ) (p : ℕ)
    (hp : 0 < p) (hv : AtMostValent p P.eval)
    (hlow : ∀ j < p, P.coeff j = 0) (hd : P.natDegree ≤ 3*p)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff :=
  saturated_origin_goodman_row P p n hp hn hv hlow (by omega)

end Goodman
end
end
