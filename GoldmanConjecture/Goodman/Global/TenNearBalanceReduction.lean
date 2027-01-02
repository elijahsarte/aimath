module

public import Goodman.Global.TenNearLowerDeficits

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- The first exceptional row balance suffices for every row by exact deficit domination. -/
theorem valence_7_degree_17_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (hb : 71610*‖P.coeff 1‖+26579*‖P.coeff 2‖+8204*‖P.coeff 3‖+1961*‖P.coeff 4‖+318*‖P.coeff 5‖+21*‖P.coeff 6‖ ≤ 4*‖P.coeff 7‖)
    (n : ℕ) (hn : 7 < n) : ‖P.coeff n‖ ≤ bound 7 n P.coeff := by
  have hb2 : 174344*‖P.coeff 1‖+54658*‖P.coeff 2‖+9331*‖P.coeff 3‖ ≤ 1460*‖P.coeff 4‖+1519*‖P.coeff 5‖+454*‖P.coeff 6‖+60*‖P.coeff 7‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7)]
  have hb3 : 314176*‖P.coeff 1‖+13183*‖P.coeff 2‖ ≤ 65912*‖P.coeff 3‖+48464*‖P.coeff 4‖+18880*‖P.coeff 5‖+4225*‖P.coeff 6‖+440*‖P.coeff 7‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7)]
  have hb4 : 150684*‖P.coeff 1‖ ≤ 519944*‖P.coeff 2‖+537697*‖P.coeff 3‖+301088*‖P.coeff 4‖+105889*‖P.coeff 5‖+22232*‖P.coeff 6‖+2170*‖P.coeff 7‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7)]
  exact valence_7_degree_17_goodman_all_balances P hd h0 hv hb hb2 hb3 hb4 n hn

/-- Any exact-degree counterexample must strictly violate the first balance. -/
theorem valence_7_degree_17_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 17)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 7 P.eval)
    (n : ℕ) (hn : 7 < n) (hbad : bound 7 n P.coeff < ‖P.coeff n‖) :
    4*‖P.coeff 7‖ < 71610*‖P.coeff 1‖+26579*‖P.coeff 2‖+8204*‖P.coeff 3‖+1961*‖P.coeff 4‖+318*‖P.coeff 5‖+21*‖P.coeff 6‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_7_degree_17_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

/-- The first exceptional row balance suffices for every row by exact deficit domination. -/
theorem valence_8_degree_18_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (hb : 163762*‖P.coeff 1‖+65968*‖P.coeff 2‖+22393*‖P.coeff 3‖+6034*‖P.coeff 4‖+1171*‖P.coeff 5‖+124*‖P.coeff 6‖ ≤ 8*‖P.coeff 7‖+6*‖P.coeff 8‖)
    (n : ℕ) (hn : 8 < n) : ‖P.coeff n‖ ≤ bound 8 n P.coeff := by
  have hb2 : 353488*‖P.coeff 1‖+90260*‖P.coeff 2‖ ≤ 8510*‖P.coeff 3‖+23689*‖P.coeff 4‖+13556*‖P.coeff 5‖+4504*‖P.coeff 6‖+902*‖P.coeff 7‖+91*‖P.coeff 8‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
  have hb3 : 404652*‖P.coeff 1‖ ≤ 357936*‖P.coeff 2‖+496885*‖P.coeff 3‖+334376*‖P.coeff 4‖+147319*‖P.coeff 5‖+43376*‖P.coeff 6‖+7914*‖P.coeff 7‖+696*‖P.coeff 8‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8)]
  exact valence_8_degree_18_goodman_all_balances P hd h0 hv hb hb2 hb3 n hn

/-- Any exact-degree counterexample must strictly violate the first balance. -/
theorem valence_8_degree_18_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 18)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 8 P.eval)
    (n : ℕ) (hn : 8 < n) (hbad : bound 8 n P.coeff < ‖P.coeff n‖) :
    8*‖P.coeff 7‖+6*‖P.coeff 8‖ < 163762*‖P.coeff 1‖+65968*‖P.coeff 2‖+22393*‖P.coeff 3‖+6034*‖P.coeff 4‖+1171*‖P.coeff 5‖+124*‖P.coeff 6‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_8_degree_18_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

/-- The first exceptional row balance suffices for every row by exact deficit domination. -/
theorem valence_9_degree_19_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (hb : 341632*‖P.coeff 1‖+143430*‖P.coeff 2‖+49784*‖P.coeff 3‖+13077*‖P.coeff 4‖+2090*‖P.coeff 5‖ ≤ 36*‖P.coeff 6‖+130*‖P.coeff 7‖+41*‖P.coeff 8‖+8*‖P.coeff 9‖)
    (n : ℕ) (hn : 9 < n) : ‖P.coeff n‖ ≤ bound 9 n P.coeff := by
  have hb2 : 295848*‖P.coeff 1‖+5384*‖P.coeff 2‖ ≤ 92774*‖P.coeff 3‖+84223*‖P.coeff 4‖+45887*‖P.coeff 5‖+17242*‖P.coeff 6‖+4462*‖P.coeff 7‖+739*‖P.coeff 8‖+63*‖P.coeff 9‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9)]
  exact valence_9_degree_19_goodman_all_balances P hd h0 hv hb hb2 n hn

/-- Any exact-degree counterexample must strictly violate the first balance. -/
theorem valence_9_degree_19_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 19)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 9 P.eval)
    (n : ℕ) (hn : 9 < n) (hbad : bound 9 n P.coeff < ‖P.coeff n‖) :
    36*‖P.coeff 6‖+130*‖P.coeff 7‖+41*‖P.coeff 8‖+8*‖P.coeff 9‖ < 341632*‖P.coeff 1‖+143430*‖P.coeff 2‖+49784*‖P.coeff 3‖+13077*‖P.coeff 4‖+2090*‖P.coeff 5‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_9_degree_19_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

/-- The first exceptional row balance suffices for every row by exact deficit domination. -/
theorem valence_10_degree_20_goodman_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (hb : 326372*‖P.coeff 1‖+133994*‖P.coeff 2‖+40707*‖P.coeff 3‖+5512*‖P.coeff 4‖ ≤ 2667*‖P.coeff 5‖+2261*‖P.coeff 6‖+892*‖P.coeff 7‖+226*‖P.coeff 8‖+39*‖P.coeff 9‖+5*‖P.coeff 10‖)
    (n : ℕ) (hn : 10 < n) : ‖P.coeff n‖ ≤ bound 10 n P.coeff := by
  have hb2 : 588732*‖P.coeff 1‖ ≤ 793974*‖P.coeff 2‖+1167536*‖P.coeff 3‖+926833*‖P.coeff 4‖+522302*‖P.coeff 5‖+219359*‖P.coeff 6‖+68324*‖P.coeff 7‖+15175*‖P.coeff 8‖+2198*‖P.coeff 9‖+165*‖P.coeff 10‖ := by
    linarith only [hb, norm_nonneg (P.coeff 1), norm_nonneg (P.coeff 2), norm_nonneg (P.coeff 3), norm_nonneg (P.coeff 4), norm_nonneg (P.coeff 5), norm_nonneg (P.coeff 6), norm_nonneg (P.coeff 7), norm_nonneg (P.coeff 8), norm_nonneg (P.coeff 9), norm_nonneg (P.coeff 10)]
  exact valence_10_degree_20_goodman_all_balances P hd h0 hv hb hb2 n hn

/-- Any exact-degree counterexample must strictly violate the first balance. -/
theorem valence_10_degree_20_counterexample_first_balance (P : Polynomial ℂ) (hd : P.natDegree = 20)
    (h0 : P.coeff 0 = 0) (hv : AtMostValent 10 P.eval)
    (n : ℕ) (hn : 10 < n) (hbad : bound 10 n P.coeff < ‖P.coeff n‖) :
    2667*‖P.coeff 5‖+2261*‖P.coeff 6‖+892*‖P.coeff 7‖+226*‖P.coeff 8‖+39*‖P.coeff 9‖+5*‖P.coeff 10‖ < 326372*‖P.coeff 1‖+133994*‖P.coeff 2‖+40707*‖P.coeff 3‖+5512*‖P.coeff 4‖ := by
  by_contra hh
  exact (not_le_of_gt hbad) (valence_10_degree_20_goodman_first_balance P hd h0 hv (le_of_not_gt hh) n hn)

end Goodman
end
end
