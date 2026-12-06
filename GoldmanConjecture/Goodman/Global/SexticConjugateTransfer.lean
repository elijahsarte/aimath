module

public import Goodman.Global.SexticQuarterCrossings
public import Goodman.Global.SexticPhaseRadius

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- For a normalized two-conjugate-pair quotient, transfer the certified
scalar fourth row to an actual polynomial. The three coefficient identities
and normalized real evaluation are explicit hypotheses. -/
theorem bivalent_sextic_conjugate_fourth_transfer (P Q : Polynomial ℂ)
    (u a b A B : ℝ) (hu : 0 < u)
    (hf : P = X*(X-C (u : ℂ))*Q) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (h0 : Q.coeff 0 = 1) (h1 : Q.coeff 1 = ((2*(a+A) : ℝ) : ℂ))
    (h2 : Q.coeff 2 = ((b+B+4*a*A : ℝ) : ℂ))
    (h3 : Q.coeff 3 = ((2*(a*B+A*b) : ℝ) : ℂ))
    (ha : 0 ≤ a) (hA : 0 ≤ A) (ha1 : a ≤ 1) (hA1 : A ≤ 1)
    (hab : a^2 ≤ b) (hAB : A^2 ≤ B) (hb : b ≤ 1) (hB : B ≤ 1)
    (hv : AtMostValent 2 P.eval)
    (heval : ∀ z : ℂ, P.eval z = z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) :
    ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  by_contra hbad
  have hlt : bound 2 4 P.coeff < ‖P.coeff 4‖ := lt_of_not_ge hbad
  have hq : Q.coeff 0 ≠ 0 := by rw [h0] <;> norm_num
  obtain ⟨_,hr⟩ := sextic_fourth_counterexample_radius_sharp P Q (u : ℂ) hf hd hE hq hlt
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at hr
  obtain ⟨_,_,hm,_⟩ := sextic_fourth_counterexample_refined P Q (u : ℂ) hf hd hE hlt
  rw [h0,h1,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 2*(a+A) by positivity)] at hm
  have hv' : AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
    have he : P.eval = (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := funext heval
    rw [← he]
    exact hv
  have hs := bivalent_conjugate_pair_fourth_scalar_bound u a b A B hu (le_of_lt hr)
    ha1 hA1 hab hAB hb hB (by linarith only [hm]) hv'
  obtain ⟨hp1,hp2⟩ := zero_pair_normalized_low_norms P Q (u : ℂ) hf hq
  rw [h0,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,norm_one,mul_one] at hp1
  have hp2' : ‖P.coeff 2‖ = |1-u*(2*(a+A))| := by
    rw [hp2,h0,h1,norm_one,one_mul,div_one]
    have he : (1 : ℂ)-(u : ℂ)*((2*(a+A) : ℝ) : ℂ) = ((1-u*(2*(a+A)) : ℝ) : ℂ) := by push_cast <;> ring
    rw [he,Complex.norm_real,Real.norm_eq_abs]
  have hp4 : P.coeff 4 = Q.coeff 2-(u : ℂ)*Q.coeff 3 := by
    rw [hf,mul_assoc]
    change (X*((X-C (u : ℂ))*Q)).coeff (3+1) = _
    have hx : (X*Q).coeff 3 = Q.coeff 2 := coeff_X_mul Q 2
    have hc : (C (u : ℂ)*Q).coeff 3 = (u : ℂ)*Q.coeff 3 := by rw [coeff_C_mul]
    have hout : (X*((X-C (u : ℂ))*Q)).coeff (3+1) = ((X-C (u : ℂ))*Q).coeff 3 :=
      coeff_X_mul ((X-C (u : ℂ))*Q) 3
    rw [hout,sub_mul,coeff_sub,hx,hc]
  have hp4' : ‖P.coeff 4‖ = |b+B+4*a*A-u*(2*(a*B+A*b))| := by
    rw [hp4,h2,h3]
    have he : ((b+B+4*a*A : ℝ) : ℂ)-(u : ℂ)*((2*(a*B+A*b) : ℝ) : ℂ) =
        ((b+B+4*a*A-u*(2*(a*B+A*b)) : ℝ) : ℂ) := by push_cast <;> ring
    rw [he,Complex.norm_real,Real.norm_eq_abs]
  norm_num [bound,D,Finset.sum_range_succ,Nat.factorial] at hlt
  rw [hp1,hp2',hp4'] at hlt
  linarith only [hlt,hs]

end Goodman
end
end
