module

public import Goodman.Global.SexticConjugateTransfer

open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Multiplication by a normalized quadratic: four coefficients computed
using typed shifts, rather than expanding a convolution. -/
theorem normalized_quadratic_low_coeffs (R : Polynomial ℂ) (v w : ℂ) :
    (R*(1+C v*X+C w*X^2)).coeff 0 = R.coeff 0 ∧
    (R*(1+C v*X+C w*X^2)).coeff 1 = R.coeff 1+v*R.coeff 0 ∧
    (R*(1+C v*X+C w*X^2)).coeff 2 = R.coeff 2+v*R.coeff 1+w*R.coeff 0 ∧
    (R*(1+C v*X+C w*X^2)).coeff 3 = R.coeff 3+v*R.coeff 2+w*R.coeff 1 := by
  have he : R*(1+C v*X+C w*X^2) = R+X*(C v*R)+X*(X*(C w*R)) := by ring
  have hx (S : Polynomial ℂ) (j : ℕ) : (X*S).coeff (j+1) = S.coeff j := coeff_X_mul S j
  have hz (S : Polynomial ℂ) : (X*S).coeff 0 = 0 := by simp
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · simp
  · rw [coeff_add,coeff_add,hx (C v*R) 0,hx (X*(C w*R)) 0,hz,coeff_C_mul,add_zero]
  · rw [coeff_add,coeff_add,hx (C v*R) 1,hx (X*(C w*R)) 1,hx (C w*R) 0,coeff_C_mul,coeff_C_mul]
  · rw [coeff_add,coeff_add,hx (C v*R) 2,hx (X*(C w*R)) 2,hx (C w*R) 1,coeff_C_mul,coeff_C_mul]

/-- The normalized two-quadratic product supplies all four low coefficients. -/
theorem conjugate_quartic_low_coeffs (Q : Polynomial ℂ) (v w V W : ℂ)
    (hfac : Q = (1+C v*X+C w*X^2)*(1+C V*X+C W*X^2)) :
    Q.coeff 0 = 1 ∧ Q.coeff 1 = v+V ∧ Q.coeff 2 = w+W+v*V ∧
    Q.coeff 3 = v*W+V*w := by
  let R : Polynomial ℂ := 1+C v*X+C w*X^2
  have hR := normalized_quadratic_low_coeffs (1 : Polynomial ℂ) v w
  rw [one_mul] at hR
  have h0 : (1 : Polynomial ℂ).coeff 0 = 1 := by simp
  have h1 : (1 : Polynomial ℂ).coeff 1 = 0 := by
    change (C (1 : ℂ)).coeff 1 = 0
    first
    | exact coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0)
    | rw [coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0)]
  have h2 : (1 : Polynomial ℂ).coeff 2 = 0 := by
    change (C (1 : ℂ)).coeff 2 = 0
    first
    | exact coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0)
    | rw [coeff_C, if_neg (by decide : (2 : ℕ) ≠ 0)]
  have h3 : (1 : Polynomial ℂ).coeff 3 = 0 := by
    change (C (1 : ℂ)).coeff 3 = 0
    first
    | exact coeff_C_of_ne_zero (by decide : (3 : ℕ) ≠ 0)
    | rw [coeff_C, if_neg (by decide : (3 : ℕ) ≠ 0)]
  obtain ⟨hr0,hr1,hr2,hr3⟩ := hR
  change R.coeff 0 = _ at hr0
  change R.coeff 1 = _ at hr1
  change R.coeff 2 = _ at hr2
  change R.coeff 3 = _ at hr3
  rw [h0] at hr0
  simp only [h0,h1,mul_one,zero_add] at hr1
  simp only [h0,h1,h2,mul_zero,add_zero,mul_one,zero_add] at hr2
  simp only [h1,h2,h3,mul_zero,add_zero] at hr3
  have h := normalized_quadratic_low_coeffs R V W
  change Q = R*(1+C V*X+C W*X^2) at hfac
  rw [← hfac,hr0,hr1,hr2,hr3] at h
  obtain ⟨hc0,hc1,hc2,hc3⟩ := h
  refine ⟨hc0,?_,?_,?_⟩
  · rw [hc1]; ring
  · rw [hc2]; ring
  · rw [hc3]; ring

/-- Transfer the fourth row using the normalized polynomial factorization
itself, without independently supplied coefficient or evaluation identities. -/
theorem bivalent_sextic_conjugate_fourth_factorization (P Q : Polynomial ℂ)
    (u a b A B : ℝ) (hu : 0 < u)
    (hf : P = X*(X-C (u : ℂ))*Q) (hd : Q.natDegree = 4)
    (hE : ∀ z ∈ Q.roots, 1 ≤ ‖z‖)
    (hfac : Q = (1+C (2*(a : ℂ))*X+C (b : ℂ)*X^2)*
      (1+C (2*(A : ℂ))*X+C (B : ℂ)*X^2))
    (ha : 0 ≤ a) (hA : 0 ≤ A) (ha1 : a ≤ 1) (hA1 : A ≤ 1)
    (hab : a^2 ≤ b) (hAB : A^2 ≤ B) (hb : b ≤ 1) (hB : B ≤ 1)
    (hv : AtMostValent 2 P.eval) : ‖P.coeff 4‖ ≤ bound 2 4 P.coeff := by
  obtain ⟨h0,h1,h2,h3⟩ := conjugate_quartic_low_coeffs Q (2*(a : ℂ)) (b : ℂ) (2*(A : ℂ)) (B : ℂ) hfac
  have h1' : Q.coeff 1 = ((2*(a+A) : ℝ) : ℂ) := by
    rw [h1]
    push_cast
    ring
  have h2' : Q.coeff 2 = ((b+B+4*a*A : ℝ) : ℂ) := by
    rw [h2]
    push_cast
    ring
  have h3' : Q.coeff 3 = ((2*(a*B+A*b) : ℝ) : ℂ) := by
    rw [h3]
    push_cast
    ring
  have heval (z : ℂ) : P.eval z = z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2) := by
    rw [hf,hfac]
    simp only [eval_mul,eval_sub,eval_add,eval_X,eval_C,eval_one,eval_pow,mul_assoc]
  exact bivalent_sextic_conjugate_fourth_transfer P Q u a b A B hu hf hd hE h0 h1' h2' h3'
    ha hA ha1 hA1 hab hAB hb hB hv heval

end Goodman
end
end
