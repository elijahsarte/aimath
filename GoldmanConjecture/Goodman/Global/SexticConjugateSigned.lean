module

public import Goodman.Global.SexticConjugateFactorization

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- A hypothetical fourth-row violation forces both real conjugate-pair
centers to be positive, rather than requiring this as an assumption. -/
theorem sextic_conjugate_fourth_centers_positive (P Q : Polynomial ℂ)
    (u a b A B : ℝ) (hu : 0 < u)
    (hf : P = X*(X-C (u : ℂ))*Q) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hfac : Q = (1+C (2*(a : ℂ))*X+C (b : ℂ)*X^2)*
      (1+C (2*(A : ℂ))*X+C (B : ℂ)*X^2))
    (ha1 : a ≤ 1) (hA1 : A ≤ 1)
    (hbad : bound 2 4 P.coeff < ‖P.coeff 4‖) :
    0 < a ∧ 0 < A := by
  obtain ⟨h0,h1,_,_⟩ := conjugate_quartic_low_coeffs Q (2*(a : ℂ)) (b : ℂ) (2*(A : ℂ)) (B : ℂ) hfac
  have hq : Q.coeff 0 ≠ 0 := by rw [h0]; norm_num
  have h1' : Q.coeff 1 = ((2*(a+A) : ℝ) : ℂ) := by
    rw [h1]
    push_cast
    ring
  have h := sextic_fourth_counterexample_phase P Q (u : ℂ) hf hd hE hq hbad
  have hp : 691/224*‖(u : ℂ)‖ < ((u : ℂ)*(Q.coeff 1/Q.coeff 0)).re := h.2.1
  rw [h0,h1',div_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,Complex.mul_re] at hp
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hp
  have hs : (691/224 : ℝ) < 2*(a+A) := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (le_of_lt hu)
    nlinarith only [hh,hp]
  exact ⟨by linarith only [hs,hA1],by linarith only [hs,ha1]⟩

/-- Normalized real two-conjugate-pair fourth row, with no sign assumption
on either pair center. The positive real interior zero is still required. -/
theorem bivalent_sextic_conjugate_fourth_signed (P Q : Polynomial ℂ)
    (u a b A B : ℝ) (hu : 0 < u)
    (hf : P = X*(X-C (u : ℂ))*Q) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hfac : Q = (1+C (2*(a : ℂ))*X+C (b : ℂ)*X^2)*
      (1+C (2*(A : ℂ))*X+C (B : ℂ)*X^2))
    (ha1 : a ≤ 1) (hA1 : A ≤ 1)
    (hab : a^2 ≤ b) (hAB : A^2 ≤ B) (hb : b ≤ 1) (hB : B ≤ 1)
    (hv : AtMostValent 2 P.eval) : ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  by_contra hbad
  have hlt := lt_of_not_ge hbad
  obtain ⟨ha,hA⟩ := sextic_conjugate_fourth_centers_positive P Q u a b A B hu hf hd hE hfac ha1 hA1 hlt
  exact hbad (bivalent_sextic_conjugate_fourth_factorization P Q u a b A B hu hf hd hE hfac
    (le_of_lt ha) (le_of_lt hA) ha1 hA1 hab hAB hb hB hv)

end Goodman
end
end
