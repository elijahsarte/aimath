module

public import Goodman.Global.SexticBoundaryConcentration

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A small aligned quotient boundary value gives a small value of the full
polynomial relative to its first coefficient. No reality assumption is needed. -/
theorem zero_pair_boundary_value_transfer (P Q : Polynomial ℂ) (u e : ℂ)
    (hf : P = X*(X-C u)*Q) (hq : Q.coeff 0 ≠ 0)
    (hr : 1/7 < ‖u‖) (he : ‖e‖ = 1)
    (hs : ‖Q.eval (-e)‖ < ‖Q.coeff 0‖/16) :
    ‖P.eval (-e)‖ < ‖P.coeff 1‖/2 := by
  have h1 := (zero_pair_normalized_low_norms P Q u hf hq).1
  have hval : P.eval (-e) = (-e)*((-e)-u)*Q.eval (-e) := by
    rw [hf]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
  have ht := norm_sub_le (-e) u
  rw [norm_neg,he] at ht
  have hp : 0 < 1+‖u‖ := by positivity
  have hmul := mul_le_mul_of_nonneg_right ht (norm_nonneg (Q.eval (-e)))
  have hstrict := mul_lt_mul_of_pos_left hs hp
  have hqpos := norm_pos_iff.mpr hq
  have hr' : (1+‖u‖)/16 < ‖u‖/2 := by linarith only [hr]
  have hgap := mul_lt_mul_of_pos_right hr' hqpos
  rw [hval,norm_mul,norm_mul,norm_neg,he,one_mul,h1]
  nlinarith only [hmul,hstrict,hgap]

/-- Fourth-row counterexamples with the normalized factorization have a unit
boundary point with value less than half the first coefficient magnitude. -/
theorem sextic_fourth_exists_small_polynomial_boundary_value (P Q : Polynomial ℂ) (u a b c d : ℂ)
    (hf : P = X*(X-C u)*Q) (hdeg : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) (hq : Q.coeff 0 ≠ 0)
    (hcoeff : Q.coeff 1 = (a+b+c+d)*Q.coeff 0)
    (hfac : Q = C (Q.coeff 0)*(1+C a*X)*(1+C b*X)*(1+C c*X)*(1+C d*X))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ‖Q.eval (-e)‖ < ‖Q.coeff 0‖/16 ∧
      ‖P.eval (-e)‖ < ‖P.coeff 1‖/2 := by
  obtain ⟨hr,_,_,_⟩ := sextic_fourth_counterexample_refined P Q u hf hdeg hE hbad
  obtain ⟨e,he,hs⟩ := sextic_fourth_exists_small_boundary_value P Q u a b c d hf hdeg hE hq hcoeff hfac ha hb hc hd hbad
  exact ⟨e,he,hs,zero_pair_boundary_value_transfer P Q u e hf hq hr he hs⟩

end Goodman
end
end
