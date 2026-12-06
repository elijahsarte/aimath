module

public import Goodman.Global.ElevenNearBalanceReduction
public import Goodman.Global.ElevenNearFirstDeficits
public import Goodman.Global.TargetInputCeiling
public import Goodman.Global.TargetAdjustedMajorant
public import Goodman.Global.SexticStrongBoundaryRatio
public import Goodman.Global.SexticConjugateSigned

open Polynomial
@[expose] public section
noncomputable section
namespace Goodman

/-- The eight explicit sufficient first balances, with no extra restriction at higher valence. -/
def elevenFirstBalance (P : Polynomial ℂ) (p : ℕ) : Prop :=
  match p with
  | 8 => 387430*‖P.coeff 1‖+148132*‖P.coeff 2‖+48968*‖P.coeff 3‖+13343*‖P.coeff 4‖+2793*‖P.coeff 5‖+390*‖P.coeff 6‖+19*‖P.coeff 7‖ ≤ 5*‖P.coeff 8‖
  | 9 => 891108*‖P.coeff 1‖+367098*‖P.coeff 2‖+131948*‖P.coeff 3‖+39652*‖P.coeff 4‖+9399*‖P.coeff 5‖+1586*‖P.coeff 6‖+136*‖P.coeff 7‖ ≤ 14*‖P.coeff 8‖+7*‖P.coeff 9‖
  | 10 => 1893336*‖P.coeff 1‖+817464*‖P.coeff 2‖+305082*‖P.coeff 3‖+93188*‖P.coeff 4‖+21241*‖P.coeff 5‖+2787*‖P.coeff 6‖ ≤ 162*‖P.coeff 7‖+186*‖P.coeff 8‖+51*‖P.coeff 9‖+9*‖P.coeff 10‖
  | 11 => 3735830*‖P.coeff 1‖+1625246*‖P.coeff 2‖+581028*‖P.coeff 3‖+147135*‖P.coeff 4‖+10994*‖P.coeff 5‖ ≤ 12142*‖P.coeff 6‖+7643*‖P.coeff 7‖+2591*‖P.coeff 8‖+584*‖P.coeff 9‖+92*‖P.coeff 10‖+11*‖P.coeff 11‖
  | 12 => 6810976*‖P.coeff 1‖+2755202*‖P.coeff 2‖+726337*‖P.coeff 3‖ ≤ 53496*‖P.coeff 4‖+208583*‖P.coeff 5‖+148396*‖P.coeff 6‖+68814*‖P.coeff 7‖+23329*‖P.coeff 8‖+5857*‖P.coeff 9‖+1066*‖P.coeff 10‖+137*‖P.coeff 11‖+13*‖P.coeff 12‖
  | 13 => 11141896*‖P.coeff 1‖+3207911*‖P.coeff 2‖ ≤ 657768*‖P.coeff 3‖+1797338*‖P.coeff 4‖+1558846*‖P.coeff 5‖+939753*‖P.coeff 6‖+436816*‖P.coeff 7‖+160124*‖P.coeff 8‖+46029*‖P.coeff 9‖+10132*‖P.coeff 10‖+1640*‖P.coeff 11‖+186*‖P.coeff 12‖+15*‖P.coeff 13‖
  | 14 => 14579481*‖P.coeff 1‖ ≤ 2151644*‖P.coeff 2‖+9744769*‖P.coeff 3‖+10623438*‖P.coeff 4‖+8062883*‖P.coeff 5‖+4814956*‖P.coeff 6‖+2339073*‖P.coeff 7‖+930556*‖P.coeff 8‖+301109*‖P.coeff 9‖+77853*‖P.coeff 10‖+15604*‖P.coeff 11‖+2314*‖P.coeff 12‖+239*‖P.coeff 13‖+17*‖P.coeff 14‖
  | 15 => 5808944*‖P.coeff 1‖ ≤ 34655124*‖P.coeff 2‖+51316214*‖P.coeff 3‖+48894334*‖P.coeff 4‖+36376308*‖P.coeff 5‖+22239968*‖P.coeff 6‖+11363446*‖P.coeff 7‖+4866858*‖P.coeff 8‖+1738090*‖P.coeff 9‖+511214*‖P.coeff 10‖+121295*‖P.coeff 11‖+22477*‖P.coeff 12‖+3096*‖P.coeff 13‖+296*‖P.coeff 14‖+19*‖P.coeff 15‖
  | _ => True

/-- Unified exact eleven-extra-degree theorem using one sufficient balance per low valence. -/
theorem batch82_eleven_first_balance_goodman (P : Polynomial ℂ) (p : ℕ)
    (hp : 8 ≤ p) (hd : P.natDegree = p+11) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (hb : elevenFirstBalance P p)
    (n : ℕ) (hn : p < n) : ‖P.coeff n‖ ≤ bound p n P.coeff := by
  by_cases hlarge : 16 ≤ p
  · exact polynomial_degree_le_p_add_eleven_goodman P p hlarge hd.le h0 hv n hn
  have hsmall : p ≤ 15 := by omega
  interval_cases p
  · exact valence_8_degree_19_goodman_first_balance P hd h0 hv hb n hn
  · exact valence_9_degree_20_goodman_first_balance P hd h0 hv hb n hn
  · exact valence_10_degree_21_goodman_first_balance P hd h0 hv hb n hn
  · exact valence_11_degree_22_goodman_first_balance P hd h0 hv hb n hn
  · exact valence_12_degree_23_goodman_first_balance P hd h0 hv hb n hn
  · exact valence_13_degree_24_goodman_balanced_exact P hd h0 hv hb n hn
  · exact valence_14_degree_25_goodman_balanced_exact P hd h0 hv hb n hn
  · exact valence_15_degree_26_goodman_balanced_exact P hd h0 hv hb n hn

/-- A violation forces both failure of the first balance and a nonzero exceptional input. -/
theorem batch82_eleven_counterexample (P : Polynomial ℂ) (p : ℕ)
    (hp : 8 ≤ p) (hd : P.natDegree = p+11) (h0 : P.coeff 0 = 0)
    (hv : AtMostValent p P.eval) (n : ℕ) (hn : p < n)
    (hbad : bound p n P.coeff < ‖P.coeff n‖) :
    p ≤ 15 ∧ ¬elevenFirstBalance P p ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ elevenBadInput p (n-p) ∧ P.coeff k ≠ 0 := by
  have hsmall : p ≤ 15 := by
    by_contra h
    have hp' : 16 ≤ p := by omega
    exact (not_lt_of_ge (polynomial_degree_le_p_add_eleven_goodman P p hp' hd.le h0 hv n hn)) hbad
  refine ⟨hsmall,?_,polynomial_degree_eq_p_add_eleven_counterexample_cutoff P p hp hd h0 hv n hn hbad⟩
  intro hb
  exact (not_lt_of_ge (batch82_eleven_first_balance_goodman P p hp hd h0 hv hb n hn)) hbad

/-- Consolidated relative growth: lower and upper cross comparisons at every target offset. -/
theorem batch82_relative_weight_sandwich (p k l n t : ℕ) (hk : 0 < k) (hkl : k ≤ l)
    (hlp : l ≤ p) (hn : p < n) :
    D p k n * D p l (n+t) ≤ D p k (n+t)*D p l n ∧
      D p k (n+t)*targetAdjustedWeight p l n ≤ targetAdjustedWeight p k n*D p l (n+t) :=
  ⟨d_target_relative_input_order p k l n t hk hkl hlp hn,
    d_target_relative_input_ceiling p k l n t hk hkl hlp hn⟩

end Goodman
end
end
