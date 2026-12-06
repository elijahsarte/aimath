module

public import Goodman.Global.NearDegreeSmallDeficits

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The first exceptional-row balance alone implies all subsequent balances. -/
theorem valence_4_degree_10_goodman_first_balance_only (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 103*‖P.coeff 1‖+28*‖P.coeff 2‖+3*‖P.coeff 3‖ ≤ ‖P.coeff 4‖) (n : ℕ) (hn : 4 < n) :
    ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  have h1 : 0 ≤ ‖P.coeff 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖P.coeff 2‖ := norm_nonneg _
  have h3 : 0 ≤ ‖P.coeff 3‖ := norm_nonneg _
  have h4 : 0 ≤ ‖P.coeff 4‖ := norm_nonneg _
  exact valence_4_degree_10_goodman_all_balances P hd h0 hv hb (by linarith only [hb,h1,h2,h3,h4]) n hn

/-- Any strict violation forces failure of the first exceptional-row balance. -/
theorem valence_4_degree_10_counterexample_first_deficit (P : Polynomial ℂ) (hd : P.natDegree = 10)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (n : ℕ) (hn : 4 < n) (hbad : bound 4 n P.coeff < ‖P.coeff n‖) :
    ‖P.coeff 4‖ < 103*‖P.coeff 1‖+28*‖P.coeff 2‖+3*‖P.coeff 3‖ := by
  by_contra h
  exact (not_lt_of_ge (valence_4_degree_10_goodman_first_balance_only P hd h0 hv (le_of_not_gt h) n hn)) hbad

/-- The first exceptional-row balance alone implies all subsequent balances. -/
theorem valence_5_degree_11_goodman_first_balance_only (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 368*‖P.coeff 1‖+83*‖P.coeff 2‖ ≤ 6*‖P.coeff 3‖+11*‖P.coeff 4‖+4*‖P.coeff 5‖) (n : ℕ) (hn : 5 < n) :
    ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  have h1 : 0 ≤ ‖P.coeff 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖P.coeff 2‖ := norm_nonneg _
  have h3 : 0 ≤ ‖P.coeff 3‖ := norm_nonneg _
  have h4 : 0 ≤ ‖P.coeff 4‖ := norm_nonneg _
  have h5 : 0 ≤ ‖P.coeff 5‖ := norm_nonneg _
  exact valence_5_degree_11_goodman_all_balances P hd h0 hv hb (by linarith only [hb,h1,h2,h3,h4,h5]) n hn

/-- Any strict violation forces failure of the first exceptional-row balance. -/
theorem valence_5_degree_11_counterexample_first_deficit (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 5 < n) (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    6*‖P.coeff 3‖+11*‖P.coeff 4‖+4*‖P.coeff 5‖ < 368*‖P.coeff 1‖+83*‖P.coeff 2‖ := by
  by_contra h
  exact (not_lt_of_ge (valence_5_degree_11_goodman_first_balance_only P hd h0 hv (le_of_not_gt h) n hn)) hbad

/-- The first exceptional-row balance alone implies all subsequent balances. -/
theorem valence_4_degree_11_goodman_first_balance_only (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (hb : 478*‖P.coeff 1‖+136*‖P.coeff 2‖+21*‖P.coeff 3‖ ≤ ‖P.coeff 4‖) (n : ℕ) (hn : 4 < n) :
    ‖P.coeff n‖ ≤ bound 4 n P.coeff := by
  have h1 : 0 ≤ ‖P.coeff 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖P.coeff 2‖ := norm_nonneg _
  have h3 : 0 ≤ ‖P.coeff 3‖ := norm_nonneg _
  have h4 : 0 ≤ ‖P.coeff 4‖ := norm_nonneg _
  exact valence_4_degree_11_goodman_all_balances P hd h0 hv hb (by linarith only [hb,h1,h2,h3,h4]) (by linarith only [hb,h1,h2,h3,h4]) n hn

/-- Any strict violation forces failure of the first exceptional-row balance. -/
theorem valence_4_degree_11_counterexample_first_deficit (P : Polynomial ℂ) (hd : P.natDegree = 11)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 4 P.eval)
    (n : ℕ) (hn : 4 < n) (hbad : bound 4 n P.coeff < ‖P.coeff n‖) :
    ‖P.coeff 4‖ < 478*‖P.coeff 1‖+136*‖P.coeff 2‖+21*‖P.coeff 3‖ := by
  by_contra h
  exact (not_lt_of_ge (valence_4_degree_11_goodman_first_balance_only P hd h0 hv (le_of_not_gt h) n hn)) hbad

/-- The first exceptional-row balance alone implies all subsequent balances. -/
theorem valence_5_degree_12_goodman_first_balance_only (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 1080*‖P.coeff 1‖+355*‖P.coeff 2‖+74*‖P.coeff 3‖+4*‖P.coeff 4‖ ≤ 3*‖P.coeff 5‖) (n : ℕ) (hn : 5 < n) :
    ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  have h1 : 0 ≤ ‖P.coeff 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖P.coeff 2‖ := norm_nonneg _
  have h3 : 0 ≤ ‖P.coeff 3‖ := norm_nonneg _
  have h4 : 0 ≤ ‖P.coeff 4‖ := norm_nonneg _
  have h5 : 0 ≤ ‖P.coeff 5‖ := norm_nonneg _
  exact valence_5_degree_12_goodman_all_balances P hd h0 hv hb (by linarith only [hb,h1,h2,h3,h4,h5]) n hn

/-- Any strict violation forces failure of the first exceptional-row balance. -/
theorem valence_5_degree_12_counterexample_first_deficit (P : Polynomial ℂ) (hd : P.natDegree = 12)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 5 < n) (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    3*‖P.coeff 5‖ < 1080*‖P.coeff 1‖+355*‖P.coeff 2‖+74*‖P.coeff 3‖+4*‖P.coeff 4‖ := by
  by_contra h
  exact (not_lt_of_ge (valence_5_degree_12_goodman_first_balance_only P hd h0 hv (le_of_not_gt h) n hn)) hbad

/-- The first exceptional-row balance alone implies all subsequent balances. -/
theorem valence_5_degree_13_goodman_first_balance_only (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (hb : 2520*‖P.coeff 1‖+825*‖P.coeff 2‖+190*‖P.coeff 3‖+22*‖P.coeff 4‖ ≤ 2*‖P.coeff 5‖) (n : ℕ) (hn : 5 < n) :
    ‖P.coeff n‖ ≤ bound 5 n P.coeff := by
  have h1 : 0 ≤ ‖P.coeff 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖P.coeff 2‖ := norm_nonneg _
  have h3 : 0 ≤ ‖P.coeff 3‖ := norm_nonneg _
  have h4 : 0 ≤ ‖P.coeff 4‖ := norm_nonneg _
  have h5 : 0 ≤ ‖P.coeff 5‖ := norm_nonneg _
  exact valence_5_degree_13_goodman_all_balances P hd h0 hv hb (by linarith only [hb,h1,h2,h3,h4,h5]) (by linarith only [hb,h1,h2,h3,h4,h5]) n hn

/-- Any strict violation forces failure of the first exceptional-row balance. -/
theorem valence_5_degree_13_counterexample_first_deficit (P : Polynomial ℂ) (hd : P.natDegree = 13)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 5 P.eval)
    (n : ℕ) (hn : 5 < n) (hbad : bound 5 n P.coeff < ‖P.coeff n‖) :
    2*‖P.coeff 5‖ < 2520*‖P.coeff 1‖+825*‖P.coeff 2‖+190*‖P.coeff 3‖+22*‖P.coeff 4‖ := by
  by_contra h
  exact (not_lt_of_ge (valence_5_degree_13_goodman_first_balance_only P hd h0 hv (le_of_not_gt h) n hn)) hbad

end Goodman
end
end
